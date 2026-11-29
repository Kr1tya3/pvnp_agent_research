// mann T k seed iters restarts : simulated annealing for a k-gate monotone AND/OR circuit computing 64-bit table T (output = last gate)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64;
static u64 rs;
static inline u64 rnd(){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
int main(int argc, char **argv){
  u64 T = strtoull(argv[1], 0, 10); int k = atoi(argv[2]); rs = strtoull(argv[3],0,10)*2654435761ULL + 88172645463325252ULL;
  long iters = atol(argv[4]); int restarts = atoi(argv[5]);
  u64 X[6]; for (int i=0;i<6;i++){ X[i]=0; for(int r=0;r<64;r++) if((r>>i)&1) X[i]|=1ULL<<r; }
  int op[64], a[64], b[64]; u64 w[80];
  for (int R=0; R<restarts; R++){
    for (int g=0; g<k; g++){ op[g]=rnd()&1; a[g]=rnd()%(6+g); b[g]=rnd()%(6+g); }
    for (int i=0;i<6;i++) w[i]=X[i];
    #define EVAL(res) { for(int g=0;g<k;g++){ u64 x=w[a[g]], y=w[b[g]]; w[6+g]= op[g]? (x|y):(x&y);} res=__builtin_popcountll(w[5+k]^T); }
    int cur; EVAL(cur);
    double t0 = 3.0;
    for (long it=0; it<iters; it++){
      double temp = t0*(1.0-(double)it/iters)+0.05;
      int g = rnd()%k; int oo=op[g], oa=a[g], ob=b[g];
      u64 r = rnd()%10;
      if (r<2) op[g]^=1; else if (r<6) a[g]=rnd()%(6+g); else b[g]=rnd()%(6+g);
      int nw; EVAL(nw);
      if (nw<=cur || (double)(rnd()%1000000)/1e6 < exp((cur-nw)/temp)) { cur=nw; if(cur==0){
          printf("FOUND restart %d it %ld\n[", R, it);
          for(int h=0;h<k;h++) printf("%s[\"%s\", [%d, %d]]", h?", ":"", op[h]?"or":"and", a[h], b[h]);
          printf("]\n"); return 0; } }
      else { op[g]=oo; a[g]=oa; b[g]=ob; }
    }
  }
  printf("NONE\n"); return 1;
}
