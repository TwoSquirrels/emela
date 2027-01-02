# Emela のベンチマーク

目的は順位でなく，Emela が遅くなる原因を見つけること．C，JS，Emela（native / js / wasm）で同じ処理を書き，対照との比や割り当て回数を見る．

```console
$ ./run.py                      # 全問，5回，1分ほど
$ ./run.py --rounds 3 n-body    # 1問だけ
$ ./run.py --no-c-fast          # c-fast を省く（CI と同じ構成）
```

結果は `results/` に JSON と Markdown で残る．計測中はほかの負荷をかけない．

main に push するたびに `.github/workflows/bench.yml` が全問を計測し，Emela と対照（`c`・`js`）の結果を [Bencher](https://bencher.dev/perf/emela-lang) に送る（`c-fast` は手元の参考値のみで送らない）．
送る JSON は `./run.py --bmf bmf.json` で手元でも作れる．共有ランナーは CPU 機種によって実行時間が大きく変わるため，Bencher の testbed を CPU モデルごとに分けている．まずは環境ノイズを受けない `allocations`（native の総割り当て数）と `artifact-size`（JS は出力ディレクトリ内の全 `.mjs` 合計）を見て（この 2 つは CPU に依存しないため全 testbed をまとめて見られる），次に同じ testbed 内での最大サイズの `vs-c`・`vs-js` を見る．`build-time`（1 回のビルド時間，秒）と `peak-memory`（`launch.c` 経由の子プロセス最大 RSS，バイト）も併せて送る．

## 揃えていること

- 原則として全言語で同じアルゴリズム，1 スレッド，手書き SIMD なし，外部ライブラリなし
- `c` は `emela build --target native` と同じ C コンパイラ，同じフラグ．`c-fast` は `-O3` と CPU 指定を付けた参考値
- 出力は存在する最初の言語（`c` → `js` → `emela-native` の順）と一致しなければ計測しない
- 実行の順番は毎回混ぜ，中央値と四分位を出す
- `vs C`・`vs JS` は各サイズで出し，それぞれの起動時間（Emela は `empty-process`，C と JS は `empty`）を引いてから比を取る．起動時間以内に終わる小さいサイズでは比を省く．小さいサイズは起動差引のノイズが大きいため，比較は最大サイズを主に見る

## 揃っていないこと

- Emela は値が不変なので，C と JS が書き換える所で新しい値を作る．これは言語の差として測る
- `binary-trees` の C は 1 ノードごとに `malloc` と `free` を呼ぶためメモリープールを使う C より遅く，また Emela 側は `Node(Empty, Empty)` が 1 つの静的オブジェクトにまとまるため C より割り当て回数自体が少ない（サイズ 12 で約半分）
- `build-time` は，Emela では標準ライブラリと runtime の compile を含む
- WASM の `peak-memory` には wasmtime 自身のメモリー（約 19 MB）が下限として乗る
- 標準ライブラリ固有の機能（`Std.Json` や Unicode 処理など）を測る問題では `c/main.c` を置かず，JS 対照（`vs-js`）と Emela 3 ターゲット間で比べる

## 問題を足す

`problems/<名前>/` に `emela/` と，必要な対照（`c/main.c`，`js/main.mjs`．いずれも省略可）を置き，`run.py` の `SIZES` に足す．サイズは最初の引数で受け取る．特定ターゲットでビルドできない既知の制約がある場合は `run.py` の `KNOWN_FAILURES` にも足す．

## 問題を変える・退役させる

Bencher は `<問題名>/<言語>` を系列の識別子にするため，同じ名前のままアルゴリズム・入力負荷・出力形式を変えると過去のグラフと混ざり，コンパイラの変化と区別できなくなる．

- **別名でバージョニングする変更**: アルゴリズム，入力データや負荷比率，出力形式を変えるときは，既存問題を書き換えず `<問題名>-v2` のように別名で追加する．
- **同名のまま直してよい変更**: 言語の破壊的変更への最小限の構文追従（アルゴリズムや計算量が変わらない修正）や，新しいサイズの追加（`parameters.size` で区別されるため過去サイズと混ざらない）．
- **並行期間と退役**: 履歴を引き継ぎたい問題を置き換えるときは，Bencher 上で新旧の基準値を対応付けられるよう旧版をしばらく残し，比較データが揃ったら（目安として次のリリース，または 1〜2 週間）CI 時間の膨張を防ぐため別 PR で旧版を外す．既存の `n-body`・`fannkuch-redux`・`binary-trees` も含め，より良い問題や新バージョンへ置き換えるときは同じ手順で移行する．
