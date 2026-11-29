// anneal8 X0..X7 F k seed seconds iters : simulated annealing for a k-gate fan-in-two AND/OR circuit on 8 inputs.
// Rows (at most 64: the minimal true points and maximal false points of a monotone F) are bits; Xi = input i on
// the rows, F = target on the rows (hex). A monotone circuit right on these rows is right everywhere. Prints one line "OK op a b op a b ..." or "NONE".
// Only a search heuristic: the caller checks the circuit against the statement.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef uint64_t T;
static T wire[64];
static int op[48], ia[48], ib[48];
static int K;
static T F;
static uint64_t rs;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline void ev(int g) {
  wire[8 + g] = op[g] ? (wire[ia[g]] | wire[ib[g]]) : (wire[ia[g]] & wire[ib[g]]);
}
static inline int cost(void) {
  return __builtin_popcountll(wire[8 + K - 1] ^ F);
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
int main(int argc, char **argv) {
  for (int i = 0; i < 8; i++) wire[i] = strtoull(argv[1 + i], 0, 16);
  F = strtoull(argv[9], 0, 16);
  K = atoi(argv[10]); rs = 0x9E3779B97F4A7C15ULL ^ (uint64_t)atoll(argv[11]) * 0x2545F4914F6CDD1DULL; if (!rs) rs = 1;
  double lim = atof(argv[12]), t0 = now();
  long iters = argc > 13 ? atol(argv[13]) : 4000000;
  double T0 = argc > 14 ? atof(argv[14]) : 2.5, T1 = argc > 15 ? atof(argv[15]) : 0.05; long restarts = 0;
  while (now() - t0 < lim) {
    restarts++;
    for (int g = 0; g < K; g++) { op[g] = rnd() & 1; ia[g] = rnd() % (8 + g); ib[g] = rnd() % (8 + g); ev(g); }
    int cur = cost();
    for (long it = 0; it < iters; it++) {
      double temp = T0 * (1.0 - (double)it / iters) + T1;
      int g = rnd() % K, oo = op[g], oa = ia[g], ob = ib[g];
      uint64_t r = rnd();
      if ((r & 7) == 0) op[g] ^= 1;
      else if (r & 8) ia[g] = (r >> 8) % (8 + g); else ib[g] = (r >> 8) % (8 + g);
      for (int h = g; h < K; h++) ev(h);
      int nw = cost();
      if (nw <= cur || (double)(rnd() % 1000000) / 1e6 < exp((cur - nw) / temp)) {
        cur = nw;
        if (cur == 0) {
          printf("OK");
          for (int h = 0; h < K; h++) printf(" %s %d %d", op[h] ? "or" : "and", ia[h], ib[h]);
          printf("\n"); return 0;
        }
      } else { op[g] = oo; ia[g] = oa; ib[g] = ob; for (int h = g; h < K; h++) ev(h); }
      if ((it & 65535) == 0 && now() - t0 > lim) break;
    }
  }
  printf("NONE %ld\n", restarts); return 0;
}
