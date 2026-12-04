// Exact search: cover V(KG(10,5,3)) (252 five-subsets of [10]) by q maximal 3-intersecting families.
// Any cover can be listed greedily: F_1 = largest (forced up to symmetry), then each next family has
// the largest gain on the uncovered set among the remaining ones, ties -> smaller index.  Hence gains
// g_2 >= g_3 >= ..., and g_{i+1}==g_i implies idx_{i+1} > idx_i.  With r families left, cv + r*g >= 252.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define NV 252
typedef struct { uint64_t w[4]; } bs;
static bs *F; static int *sz; static long NF; static long prefix[32]; // prefix[s] = #families with size >= s
static int q; static long nodes=0, sols=0; static long chosen[64]; static long lo; // families with idx<lo excluded
static inline int cnt(const bs*a){return __builtin_popcountll(a->w[0])+__builtin_popcountll(a->w[1])+__builtin_popcountll(a->w[2])+__builtin_popcountll(a->w[3]);}
static inline int gain(const bs*f,const bs*c){return __builtin_popcountll(f->w[0]&~c->w[0])+__builtin_popcountll(f->w[1]&~c->w[1])+__builtin_popcountll(f->w[2]&~c->w[2])+__builtin_popcountll(f->w[3]&~c->w[3]);}
static int cmpsz(const void*a,const void*b){int d=cnt((const bs*)b)-cnt((const bs*)a); if(d) return d; return memcmp(a,b,sizeof(bs));}
static void rec(bs cov, int c, int gprev, long iprev){
  nodes++;
  int cv=cnt(&cov);
  if(cv==NV){ sols++; if(sols<=5){printf("SOLUTION q=%d:",q);for(int i=0;i<c;i++)printf(" %ld(%d)",chosen[i],sz[chosen[i]]);printf("\n");fflush(stdout);} return; }
  int r=q-c; if(r<=0) return;
  int gmin=(NV-cv+r-1)/r; if(gmin>gprev) return;
  long end=prefix[gmin]; // only families of size >= gmin can have gain >= gmin
  for(long i=lo;i<end;i++){
    int g=gain(&F[i],&cov);
    if(g<gmin||g>gprev) continue;
    if(g==gprev && i<=iprev) continue;
    bs c2; for(int w=0;w<4;w++) c2.w[w]=cov.w[w]|F[i].w[w];
    chosen[c]=i; rec(c2,c+1,g,i);
  }
}
int main(int argc,char**argv){
  q=atoi(argv[1]); int mode=atoi(argv[2]);
  FILE*f=fopen("fams.bin","rb"); fseek(f,0,SEEK_END); NF=ftell(f)/sizeof(bs); rewind(f);
  F=malloc(NF*sizeof(bs)); if(fread(F,sizeof(bs),NF,f)!=NF) return 1; fclose(f);
  qsort(F,NF,sizeof(bs),cmpsz); sz=malloc(NF*sizeof(int)); for(long i=0;i<NF;i++) sz[i]=cnt(&F[i]);
  for(int s=0;s<32;s++){prefix[s]=0; for(long i=0;i<NF;i++) if(sz[i]>=s) prefix[s]=i+1;}
  long first21=prefix[22];
  bs cov; 
  if(mode==0){ lo=0; cov=F[0]; chosen[0]=0; rec(cov,1,26,0); }          // some 26-family used: WLOG F[0]
  else { lo=first21; cov=F[first21]; chosen[0]=first21; rec(cov,1,21,first21); } // no 26-family, some 21-family: WLOG first21
  // (if neither: all families <=18, q*18 < 252 for q<=13)
  printf("q=%d mode=%d nodes=%ld solutions=%ld\n",q,mode,nodes,sols);
}
