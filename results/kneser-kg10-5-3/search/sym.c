// Exact search with level-2 symmetry breaking. See greedy.c for the ordering argument.
// Claim: if a q-cover containing F0 exists, then one exists of the form F0, R, F_3..F_q where
//  R is the min-index representative of its orbit under Stab(F0), gain(R) = max gain among the rest,
//  and F_3.. are greedy w.r.t. cov=F0|R (gains <= gain(R), ties by increasing index).
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define NV 252
typedef struct { uint64_t w[4]; } bs;
static bs *F; static int *sz; static long NF; static long prefix[32];
static int q; static long nodes=0, sols=0; static long chosen[64]; static long lo; static int vmask[NV]; static int vidx[1024];
static inline int cnt(const bs*a){return __builtin_popcountll(a->w[0])+__builtin_popcountll(a->w[1])+__builtin_popcountll(a->w[2])+__builtin_popcountll(a->w[3]);}
static inline int gain(const bs*f,const bs*c){return __builtin_popcountll(f->w[0]&~c->w[0])+__builtin_popcountll(f->w[1]&~c->w[1])+__builtin_popcountll(f->w[2]&~c->w[2])+__builtin_popcountll(f->w[3]&~c->w[3]);}
static int cmpbs(const bs*a,const bs*b){for(int i=3;i>=0;i--){if(a->w[i]!=b->w[i])return a->w[i]<b->w[i]?-1:1;}return 0;}
static int cmpsz(const void*a,const void*b){int d=cnt((const bs*)b)-cnt((const bs*)a); if(d) return d; return cmpbs(a,b);}
static long findfam(const bs*x){ int s=cnt(x); long L=(s+1<32)?prefix[s+1]:0, R=prefix[s]-1; while(L<=R){long M=(L+R)/2;int c=cmpbs(&F[M],x); if(!c) return M; if(c<0) L=M+1; else R=M-1;} return -1; }
static void rec(bs cov, int c, int gprev, long iprev){
  nodes++;
  int cv=cnt(&cov);
  if(cv==NV){ sols++; if(sols<=5){printf("SOLUTION q=%d:",q);for(int i=0;i<c;i++)printf(" %ld(%d)",chosen[i],sz[chosen[i]]);printf("\n");fflush(stdout);} if(getenv("STOPFIRST")){printf("nodes %ld\n",nodes);exit(0);} return; }
  int r=q-c; if(r<=0) return;
  int gmin=(NV-cv+r-1)/r; if(gmin>gprev) return;
  long end=prefix[gmin];
  int hist[32]={0};
  for(long i=lo;i<end;i++){int g=gain(&F[i],&cov); if(g>=gmin && g<=gprev) hist[g]++;}
  int b=0,left=r; for(int g=gprev;g>=gmin&&left>0;g--){int t=hist[g]<left?hist[g]:left;b+=t*g;left-=t;}
  if(b < NV-cv) return;
  for(long i=lo;i<end;i++){
    int g=gain(&F[i],&cov);
    if(g<gmin||g>gprev) continue;
    if(g==gprev && i<=iprev) continue;
    bs c2; for(int w=0;w<4;w++) c2.w[w]=cov.w[w]|F[i].w[w];
    chosen[c]=i; rec(c2,c+1,g,i);
  }
}
// permutations of [10] (as arrays) with complement flag
static void applyperm(const int*p,int comp,const bs*x,bs*y){ memset(y,0,sizeof *y);
  for(int w=0;w<4;w++){uint64_t m=x->w[w];while(m){int b=__builtin_ctzll(m);m&=m-1;int v=w*64+b;int a=vmask[v],im=0;for(int t=0;t<10;t++)if(a>>t&1)im|=1<<p[t]; if(comp)im^=1023; int u=vidx[im]; y->w[u/64]|=1ULL<<(u%64);}}}
static long *par; static long fnd(long x){while(par[x]!=x){par[x]=par[par[x]];x=par[x];}return x;}
int main(int argc,char**argv){
  q=atoi(argv[1]); int mode=atoi(argv[2]); int part=argc>3?atoi(argv[3]):0, nparts=argc>4?atoi(argv[4]):1;
  int n=0; for(int m=0;m<1024;m++) if(__builtin_popcount(m)==5){vidx[m]=n;vmask[n++]=m;}
  FILE*f=fopen("fams.bin","rb"); fseek(f,0,SEEK_END); NF=ftell(f)/sizeof(bs); rewind(f);
  F=malloc(NF*sizeof(bs)); if(fread(F,sizeof(bs),NF,f)!=NF) return 1; fclose(f);
  qsort(F,NF,sizeof(bs),cmpsz); sz=malloc(NF*sizeof(int)); for(long i=0;i<NF;i++) sz[i]=cnt(&F[i]);
  for(int s=0;s<32;s++){prefix[s]=0; for(long i=0;i<NF;i++) if(sz[i]>=s) prefix[s]=i+1;}
  long first=(mode==0)?0:prefix[22];
  // determine the defining set of F[first]
  int gens[8][10], gcomp[8], ng=0; int inS[10];
  if(mode==0){ // F_S: S = member meeting all members in >=4
    int S=-1; for(int v=0;v<NV;v++) if(F[0].w[v/64]>>(v%64)&1){int ok=1; for(int u=0;u<NV;u++) if(F[0].w[u/64]>>(u%64)&1) if(__builtin_popcount(vmask[u]&vmask[v])<4) ok=0; if(ok) S=vmask[v];}
    int a[5],b[5],na=0,nb=0; for(int t=0;t<10;t++) if(S>>t&1) a[na++]=t; else b[nb++]=t;
    printf("F0 = F_S, S mask %d\n",S);
    // generators: (a0 a1), (a0..a4), (b0 b1), (b0..b4), swap a_i<->b_i with complement
    for(int g=0;g<5;g++){for(int t=0;t<10;t++)gens[g][t]=t; gcomp[g]=0;}
    gens[0][a[0]]=a[1];gens[0][a[1]]=a[0];
    for(int i=0;i<5;i++)gens[1][a[i]]=a[(i+1)%5];
    gens[2][b[0]]=b[1];gens[2][b[1]]=b[0];
    for(int i=0;i<5;i++)gens[3][b[i]]=b[(i+1)%5];
    for(int i=0;i<5;i++){gens[4][a[i]]=b[i];gens[4][b[i]]=a[i];} gcomp[4]=1; ng=5;
  } else { // 21-family: star of T (common 3-set) or co-star (all avoid T)
    int all=1023, any=0; for(int v=0;v<NV;v++) if(F[first].w[v/64]>>(v%64)&1){all&=vmask[v]; any|=vmask[v];}
    int T = (__builtin_popcount(all)==3)? all : (1023^any);
    printf("F0 = 21-family, T mask %d (%s)\n",T,__builtin_popcount(all)==3?"star":"co-star");
    int a[10],b[10],na=0,nb=0; for(int t=0;t<10;t++) if(T>>t&1) a[na++]=t; else b[nb++]=t;
    for(int g=0;g<4;g++){for(int t=0;t<10;t++)gens[g][t]=t; gcomp[g]=0;}
    gens[0][a[0]]=a[1];gens[0][a[1]]=a[0]; for(int i=0;i<na;i++)gens[1][a[i]]=a[(i+1)%na];
    gens[2][b[0]]=b[1];gens[2][b[1]]=b[0]; for(int i=0;i<nb;i++)gens[3][b[i]]=b[(i+1)%nb]; ng=4;
  }
  // check generators fix F[first]
  for(int g=0;g<ng;g++){bs y; applyperm(gens[g],gcomp[g],&F[first],&y); if(cmpbs(&y,&F[first])){printf("generator %d does not fix F0!\n",g);return 1;}}
  par=malloc(NF*sizeof(long)); for(long i=0;i<NF;i++) par[i]=i;
  for(long i=0;i<NF;i++) for(int g=0;g<ng;g++){bs y; applyperm(gens[g],gcomp[g],&F[i],&y); long j=findfam(&y); if(j<0){printf("image not found\n");return 1;} long a=fnd(i),b=fnd(j); if(a!=b){ if(a<b) par[b]=a; else par[a]=b; }}
  long nreps=0; for(long i=0;i<NF;i++) if(fnd(i)==i) nreps++;
  printf("orbits of Stab(F0) on families: %ld\n",nreps); fflush(stdout);
  lo = (mode==0)?0:prefix[22];
  bs cov=F[first]; chosen[0]=first; nodes=1;
  int r=q-1; int gmin=(NV-cnt(&cov)+r-1)/r; long k=0;
  for(long i=lo;i<prefix[gmin];i++){ if(i==first || fnd(i)!=i) continue; int g=gain(&F[i],&cov); if(g<gmin) continue;
    if((k++)%nparts!=part) continue;
    bs c2; for(int w=0;w<4;w++) c2.w[w]=cov.w[w]|F[i].w[w]; chosen[1]=i;
    long before=nodes; rec(c2,2,g,-1);
    printf(" rep %ld size %d gain %d: nodes %ld\n",i,sz[i],g,nodes-before); fflush(stdout);
  }
  printf("q=%d mode=%d part %d/%d nodes=%ld solutions=%ld\n",q,mode,part,nparts,nodes,sols);
}
