// Bron-Kerbosch with pivoting: all maximal 3-intersecting families of 5-subsets of [10].
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#define NV 252
#define W 4
typedef struct { uint64_t w[W]; } bs;
static int vmask[NV]; static bs nb[NV];
static long cnt=0, bysize[NV+1]; static FILE *out;
static inline int bsempty(const bs*a){return !(a->w[0]|a->w[1]|a->w[2]|a->w[3]);}
static inline int bscnt(const bs*a){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a->w[i]);return c;}
static inline void bsand(bs*r,const bs*a,const bs*b){for(int i=0;i<W;i++)r->w[i]=a->w[i]&b->w[i];}
static inline int bsandcnt(const bs*a,const bs*b){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a->w[i]&b->w[i]);return c;}
static void bk(bs R, bs P, bs X){
  if(bsempty(&P)&&bsempty(&X)){cnt++;bysize[bscnt(&R)]++;fwrite(&R,sizeof R,1,out);return;}
  int best=-1,bc=-1; for(int i=0;i<W;i++){uint64_t m=P.w[i]|X.w[i];while(m){int b=__builtin_ctzll(m);m&=m-1;int u=i*64+b;int c=bsandcnt(&P,&nb[u]);if(c>bc){bc=c;best=u;}}}
  for(int i=0;i<W;i++){uint64_t m=P.w[i]&~nb[best].w[i];while(m){int b=__builtin_ctzll(m);m&=m-1;int v=i*64+b;
    bs R2=R,P2,X2;R2.w[v/64]|=1ULL<<(v%64);bsand(&P2,&P,&nb[v]);bsand(&X2,&X,&nb[v]);bk(R2,P2,X2);
    P.w[v/64]&=~(1ULL<<(v%64));X.w[v/64]|=1ULL<<(v%64);}}
}
int main(){int n=0;for(int m=0;m<1024;m++)if(__builtin_popcount(m)==5)vmask[n++]=m;
  memset(nb,0,sizeof nb);for(int a=0;a<NV;a++)for(int b=0;b<NV;b++)if(a!=b&&__builtin_popcount(vmask[a]&vmask[b])>=3)nb[a].w[b/64]|=1ULL<<(b%64);
  out=fopen("fams.bin","wb");bs R={0},P={0},X={0};for(int v=0;v<NV;v++)P.w[v/64]|=1ULL<<(v%64);
  bk(R,P,X);fclose(out);printf("total %ld\n",cnt);for(int s=0;s<=NV;s++)if(bysize[s])printf("size %d: %ld\n",s,bysize[s]);}
