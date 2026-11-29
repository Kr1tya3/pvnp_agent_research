#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 128
#define MAXW 4000
int T[N][MAXW/8]; // cover membership as char arrays
unsigned char cov[N][MAXW];
int nw;
int cnt[MAXW][MAXW/4];
int main(int argc,char**argv){
  int transpose=atoi(argv[1]); int comp=atoi(argv[2]);
  char buf[200]; int A[N][N];
  FILE*f=fopen("rows.txt","r");
  for(int u=0;u<N;u++){fscanf(f,"%s",buf);for(int v=0;v<N;v++)A[u][v]=buf[v]-'0';}
  int extra=0;
  for(int t=0;t<N;t++){int w=0;for(int i=0;i<N;i++)w+= transpose?A[i][t]:A[t][i];
    int c = comp && w>N/2; if(c) extra++;
    for(int i=0;i<N;i++){int b=transpose?A[i][t]:A[t][i]; cov[t][i]= c? !b : b;}}
  nw=N; int gates=0;
  static int pc[MAXW*MAXW/1];
  while(1){
    // count pairs
    int best=0,ba=-1,bb=-1;
    static int lst[MAXW];
    // use hashing over a dense matrix limited to nw<=MAXW (nw*nw ints)
    memset(pc,0,sizeof(int)*nw*nw);
    for(int t=0;t<N;t++){int k=0;for(int i=0;i<nw;i++)if(cov[t][i])lst[k++]=i;
      for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){int x=++pc[lst[a]*nw+lst[b]]; if(x>best){best=x;ba=lst[a];bb=lst[b];}}}
    if(best<2)break;
    int c=nw++; gates++;
    for(int t=0;t<N;t++)if(cov[t][ba]&&cov[t][bb]){cov[t][ba]=cov[t][bb]=0;cov[t][c]=1;}
  }
  int rest=0;for(int t=0;t<N;t++){int k=0;for(int i=0;i<nw;i++)k+=cov[t][i];rest+=k-1;}
  printf("shared %d rest %d comp %d total-with-255 %d\n",gates,rest,extra,gates+rest+extra+255);
}
