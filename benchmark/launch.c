/* launch <file> <command> [argument...]
 *
 * Runs the command and writes its wall seconds, CPU seconds and peak memory in bytes to the file.
 *
 * Linux counts the memory a process had before `exec` in the peak of the program it runs, so a
 * program started by Python seems to need at least the memory of Python. */
#include <stdio.h>
#include <sys/resource.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec / 1e9;
}

static double seconds(struct timeval t) { return t.tv_sec + t.tv_usec / 1e6; }

int main(int argc, char **argv) {
  if (argc < 3) return 2;
  double start = now();
  pid_t child = fork();
  if (child == 0) {
    execvp(argv[2], argv + 2);
    perror(argv[2]);
    _exit(127);
  }
  int status;
  struct rusage usage;
  if (child < 0 || wait4(child, &status, 0, &usage) < 0) {
    perror("launch");
    return 1;
  }
  double wall = now() - start;
  if (!WIFEXITED(status)) return 128 + WTERMSIG(status);

  FILE *out = fopen(argv[1], "w");
  if (out == NULL) {
    perror(argv[1]);
    return 1;
  }
#ifdef __APPLE__
  long unit = 1;
#else
  long unit = 1024;
#endif
  fprintf(out, "%.9f %.6f %ld\n", wall, seconds(usage.ru_utime) + seconds(usage.ru_stime),
          usage.ru_maxrss * unit);
  fclose(out);
  return WEXITSTATUS(status);
}
