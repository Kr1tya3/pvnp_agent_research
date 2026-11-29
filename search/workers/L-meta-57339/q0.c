#include <stdio.h>
#include <string.h>
#define N 4
#define P 16
int big=0; int w[P]; int best=100; long cnt=0; char seen[1<<16]; int nsup=0; int target;
int ok(){ for(int i=0;i<N;i++){int s=0; for(int u=0;u<P;u++) if(!(u>>i&1)){int v=u|1<<i; s+= w[u]<w[v]?w[u]:w[v];} if(s<4) return 0;} return 1;}
void rec(int k,int left){ if(k==P){ if(ok()){ int sup=0; for(int u=0;u<P;u++) if(w[u]) sup|=1<<u; if(!seen[sup]){seen[sup]=1;nsup++;} for(int u=0;u<P;u++) if(w[u]>1) big++; } return;}
 for(int x=0;x<=4&&x<=left;x++){w[k]=x; rec(k+1,left-x);} w[k]=0;}
int main(){ for(target=0;target<=20;target++){ memset(seen,0,sizeof seen); nsup=0; rec(0,target); if(nsup){ printf("min=%d supports(any sum<=min)=%d\n",target,nsup); printf("weights>1 occurrences=%d\n",big); break;} } }
