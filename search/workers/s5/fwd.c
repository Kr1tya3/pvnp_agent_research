#include <stdio.h>
#include <stdlib.h>
static unsigned A[80]; static int na; static unsigned T;
static int rec(int left){
  for(int i=0;i<na;i++) if(A[i]==T) return 1;
  if(left==0) return 0;
  if(left==1){ for(int i=0;i<na;i++) for(int j=i+1;j<na;j++){ if((A[i]|A[j])==T||(A[i]&A[j])==T) return 1;} return 0; }
  for(int i=0;i<na;i++) for(int j=i+1;j<na;j++) for(int op=0;op<2;op++){
    unsigned z= op? A[i]&A[j] : A[i]|A[j]; int dup=0; for(int t=0;t<na;t++) if(A[t]==z){dup=1;break;} if(dup) continue;
    A[na++]=z; int r=rec(left-1); na--; if(r) return 1; }
  return 0;
}
int main(int c,char**v){ T=strtoul(v[1],0,10); int K=atoi(v[2]);
  na=0; for(int s=0;s<32;s++){ unsigned r=0,cc=0; for(int x=0;x<5;x++) if((s>>x)&1) r|=31u<<(5*x); for(int y=0;y<5;y++) if((s>>y)&1) for(int x=0;x<5;x++) cc|=1u<<(5*x+y); A[na++]=r; if(cc!=r && cc!=0 && cc!=(1u<<25)-1) A[na++]=cc; }
  for(int k=0;k<=K;k++) if(rec(k)){ printf("%d\n",k); return 0;} printf("gt%d\n",K); }
