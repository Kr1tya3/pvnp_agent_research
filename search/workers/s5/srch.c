// search: does T (25-bit) have a program of <= K union/intersection gates over cylinders?
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct { uint64_t w[4]; } TT;
static int K; static unsigned T;
static int P,Q; static unsigned Trow[5]; // reduced T: P distinct rows, Q distinct cols; Trow[i] bit j
static int rowmap[5], colmap[5]; // original row -> reduced index
static int origRowsOf[5][5], nOrigRow[5];
// circuit
static int gop[10], ga[10], gb[10]; // inputs: >=0 gate index, -1-v variable v
static int nv; static int vtype[16]; // 0 = R, 1 = C
static TT gt[10]; static TT proj[8];
static long long nchk=0, found=0;
static int ans_r[5], ans_c[5];
static int curG;
static TT val(int x){ return x>=0? gt[x] : proj[-1-x]; }
static int ridx[8], cidx[8], m, n;
static uint64_t Mrow[256][4]; // M[r] as bitset over c (n<=8 -> 256 bits)
static int Mget(int r,int c){ return (Mrow[r][c>>6]>>(c&63))&1; }
// DFS over columns
static int colch[5];
static uint64_t cons[6][5][4]; // cons[depth][row] bitset of r
static int dfs(int j){
  if(j==Q){ for(int i=0;i<P;i++){ for(int r=0;r<(1<<m);r++) if((cons[j][i][r>>6]>>(r&63))&1){ans_r[i]=r;break;} } for(int jj=0;jj<Q;jj++) ans_c[jj]=colch[jj]; return 1; }
  int lo=0;
  for(int c=lo;c<(1<<n);c++){
    int ok=1;
    for(int i=0;i<P;i++){
      int want=(Trow[i]>>j)&1; uint64_t any=0;
      for(int w=0;w<4;w++){ uint64_t b=0; cons[j+1][i][w]=0; }
      for(int r=0;r<(1<<m);r++){ if(!((cons[j][i][r>>6]>>(r&63))&1)) continue; if(Mget(r,c)==want){ cons[j+1][i][r>>6]|=1ULL<<(r&63); any=1;} }
      if(!any){ok=0;break;}
    }
    if(ok){ colch[j]=c; if(dfs(j+1)) return 1; }
  }
  return 0;
}
static TT outtt;
static int check(TT f){
  nchk++;
  m=n=0; for(int v=0;v<nv;v++){ if(vtype[v]==0) ridx[m++]=v; else cidx[n++]=v; }
  if(m>8||n>8) return 0;
  for(int r=0;r<(1<<m);r++){ memset(Mrow[r],0,32); for(int c=0;c<(1<<n);c++){ int a=0; for(int t=0;t<m;t++) if((r>>t)&1) a|=1<<ridx[t]; for(int t=0;t<n;t++) if((c>>t)&1) a|=1<<cidx[t]; if((f.w[a>>6]>>(a&63))&1) Mrow[r][c>>6]|=1ULL<<(c&63);} }
  for(int i=0;i<P;i++){ memset(cons[0][i],0,32); for(int r=0;r<(1<<m);r++) cons[0][i][r>>6]|=1ULL<<(r&63); }
  return dfs(0);
}
static void report(){
  // print program: variables as masks
  printf("FOUND %d gates nv=%d\n",curG,nv);
  unsigned vm[16];
  for(int v=0;v<nv;v++){
    unsigned s=0;
    int ti=-1; for(int t=0;t<m;t++) if(ridx[t]==v) ti=t; int tc=-1; for(int t=0;t<n;t++) if(cidx[t]==v) tc=t;
    if(vtype[v]==0){ for(int x=0;x<5;x++) if((ans_r[rowmap[x]]>>ti)&1) s|=1u<<x; printf("V %d R %u\n",v,s);} 
    else { for(int y=0;y<5;y++) if((ans_c[colmap[y]]>>tc)&1) s|=1u<<y; printf("V %d C %u\n",v,s);} 
  }
  for(int g=0;g<curG;g++) printf("G %d %d %d\n",gop[g],ga[g],gb[g]);
  fflush(stdout);
}
static int unusedCount(int G){ int u=0; for(int g=0;g<G-1;g++){ int used=0; for(int h=g+1;h<G;h++) if(ga[h]==g||gb[h]==g) used=1; if(!used) u++; } return u; }
static int rec(int g, int G){
  if(g==G){ if(unusedCount(G)) return 0; if(check(gt[G-1])){ curG=G; report(); return 1;} return 0; }
  // prune: unused gates so far must be consumed by remaining gates
  { int u=0; for(int h=0;h<g;h++){int used=0; for(int k2=h+1;k2<g;k2++) if(ga[k2]==h||gb[k2]==h) used=1; if(!used) u++;} if(u > 2*(G-g)-(G-g-1)) return 0; }
  int opts[20], no=0; for(int h=0;h<g;h++) opts[no++]=h; opts[no++]=-100; opts[no++]=-101; // new R, new C
  for(int i=0;i<no;i++) for(int j=i+1;j<no;j++){
    int a=opts[i], b=opts[j];
    int nvsave=nv;
    int A,B;
    if(a==-100){ if(nv>=8) continue; vtype[nv]=0; A=-1-nv; nv++; } else A=a;
    if(b==-100){ if(nv>=8){nv=nvsave;continue;} vtype[nv]=0; B=-1-nv; nv++; } else if(b==-101){ if(nv>=8){nv=nvsave;continue;} vtype[nv]=1; B=-1-nv; nv++; } else B=b;
    for(int op=0;op<2;op++){
      ga[g]=A; gb[g]=B; gop[g]=op;
      TT x=val(A), y=val(B); for(int w=0;w<4;w++) gt[g].w[w]= op? (x.w[w]&y.w[w]) : (x.w[w]|y.w[w]);
      if(rec(g+1,G)){ return 1; }
    }
    nv=nvsave;
  }
  return 0;
}
int main(int argc,char**argv){
  T=strtoul(argv[1],0,10); K=atoi(argv[2]);
  for(int v=0;v<8;v++){ for(int w=0;w<4;w++){ uint64_t b=0; for(int t=0;t<64;t++){ int a=w*64+t; if((a>>v)&1) b|=1ULL<<t;} proj[v].w[w]=b; } }
  // reduce T: row x = bits 5x..5x+4, col y
  unsigned R[5]; for(int x=0;x<5;x++) R[x]=(T>>(5*x))&31;
  // distinct columns
  unsigned C[5]; for(int y=0;y<5;y++){ C[y]=0; for(int x=0;x<5;x++) if((R[x]>>y)&1) C[y]|=1u<<x; }
  int cq=0; unsigned cu[5]; int crep[5];
  for(int y=0;y<5;y++){ int f=-1; for(int j=0;j<cq;j++) if(cu[j]==C[y]) f=j; if(f<0){cu[cq]=C[y]; crep[cq]=y; f=cq++;} colmap[y]=f; }
  Q=cq; P=0; unsigned ru[5];
  for(int x=0;x<5;x++){ unsigned rr=0; for(int j=0;j<Q;j++) if((R[x]>>crep[j])&1) rr|=1u<<j; int f=-1; for(int i=0;i<P;i++) if(ru[i]==rr) f=i; if(f<0){ru[P]=rr; f=P++;} rowmap[x]=f; }
  for(int i=0;i<P;i++) Trow[i]=ru[i];
  printf("T=%u reduced %dx%d\n",T,P,Q);
  // k=0: cylinder?
  if(P==1||Q==1){ printf("CYL\n"); return 0; }
  for(int G=1; G<=K; G++){ nv=0; if(rec(0,G)){ return 0; } printf("none with %d gates (checks %lld)\n",G,nchk); fflush(stdout);} 
  printf("NONE\n"); return 0;
}
