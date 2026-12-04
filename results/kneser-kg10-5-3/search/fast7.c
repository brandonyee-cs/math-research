// fast7.c: fast6.c plus a certificate stream on stdout (format in cert/README.md); log on stderr.
// Faster exact cover search for KG(10,5,3). Same ordering argument as greedy.c / symd.c, plus:
//  * Greedy order: after choosing F_i with gain g, every remaining member of the cover has current gain <= g,
//    and those with gain == g have larger index. Families violating this, or with gain 0, are dropped from the subtree.
//  * Bound 1: sum of the r largest current gains >= |U|.
//  * Bound 2: with m(v) = max current gain of a remaining candidate containing v, r >= sum_{v in U} 1/m(v).
//    (Each remaining family F has |F cap U| <= m(v) for its v, so it contributes <= 1 to the sum.)
// Symmetry: levels 2..DMAX branch on orbit representatives under the stabiliser of the chosen families.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define NV 252
static void wr(const void*p,size_t n){ if(fwrite(p,1,n,stdout)!=n){fprintf(stderr,"write error\n");exit(4);} }
static void emN(long i){ int32_t x=(int32_t)i; wr("N",1); wr(&x,4); }
static void emS(long i){ int32_t x=(int32_t)i; wr("S",1); wr(&x,4); }
static void emE(void){ wr("E",1); }
typedef struct { uint64_t w[4]; } bs;
static bs *F; static int *sz; static long NF; static long prefix[32];
static int q, DMAX, TGT=NV; static long nodes=0, sols=0; static long chosen[64]; static int vmask[NV]; static int vidx[1024];
static uint8_t *G; static long NG; static long lo;
static int PART=0,NPARTS=1; static long splitcount=0; static int SPLITLEVEL=3;
static inline int cnt(const bs*a){return __builtin_popcountll(a->w[0])+__builtin_popcountll(a->w[1])+__builtin_popcountll(a->w[2])+__builtin_popcountll(a->w[3]);}
static inline int gain(const bs*f,const bs*c){return __builtin_popcountll(f->w[0]&~c->w[0])+__builtin_popcountll(f->w[1]&~c->w[1])+__builtin_popcountll(f->w[2]&~c->w[2])+__builtin_popcountll(f->w[3]&~c->w[3]);}
static int cmpbs(const bs*a,const bs*b){for(int i=3;i>=0;i--){if(a->w[i]!=b->w[i])return a->w[i]<b->w[i]?-1:1;}return 0;}
static int cmpsz(const void*a,const void*b){int d=cnt((const bs*)b)-cnt((const bs*)a); if(d) return d; return cmpbs(a,b);}
static long findfam(const bs*x){ int s=cnt(x); long L=(s+1<32)?prefix[s+1]:0, R=prefix[s]-1; while(L<=R){long M=(L+R)/2;int c=cmpbs(&F[M],x); if(!c) return M; if(c<0) L=M+1; else R=M-1;} return -1; }
static inline void img(const uint8_t*p,const bs*x,bs*y){memset(y,0,sizeof *y);for(int w=0;w<4;w++){uint64_t m=x->w[w];while(m){int b=__builtin_ctzll(m);m&=m-1;int u=p[w*64+b];y->w[u>>6]|=1ULL<<(u&63);}}}
static void report(int c){ sols++; if(sols<=5){fprintf(stderr,"SOLUTION q=%d:",q);for(int i=0;i<c;i++)fprintf(stderr," %ld(%d)",chosen[i],sz[chosen[i]]);fprintf(stderr,"\n");fflush(stderr);} if(getenv("STOPFIRST")){fprintf(stderr,"nodes %ld\n",nodes);exit(0);} }
static double inv[32]; static double PW=1,PEST=0,GEST=0,PCOST=0,GCOST=0; static int PROBE=0; static long nleaf=0; static double PD[64],PC[64],GD[64],GC[64];
// candidate lists: per depth buffer
static long *buf[64]; static uint8_t *gbuf[64];
// Filter parent list into child list: keep families with 1 <= gain <= gcap, and (gain<gcap or idx>itie). Returns count.
static long filter(const long*L,long n,const bs*cov,int gcap,long itie,long*out,uint8_t*gout){
  long m=0; for(long k=0;k<n;k++){long i=L[k]; int g=gain(&F[i],cov); if(g<1||g>gcap) continue; if(g==gcap && i<=itie) continue; out[m]=i; gout[m]=g; m++;} return m; }
// bounds; returns 1 if node may contain a solution
static int bounds(const long*L,const uint8_t*gl,long n,const bs*cov,int r,int cv){
  int need=TGT-cv; if(need<=0) return 1;
  int hist[32]={0}; for(long k=0;k<n;k++) hist[gl[k]]++;
  int b=0,left=r; for(int g=31;g>=1&&left>0;g--){int t=hist[g]<left?hist[g]:left;b+=t*g;left-=t;} if(b<need) return 0;
  if(TGT==NV){ // bound 2 (only for full covers)
    bs Bg[32]; memset(Bg,0,sizeof Bg);
    for(long k=0;k<n;k++){ const bs*f=&F[L[k]]; bs*d=&Bg[gl[k]]; d->w[0]|=f->w[0]; d->w[1]|=f->w[1]; d->w[2]|=f->w[2]; d->w[3]|=f->w[3]; }
    bs seen; for(int w=0;w<4;w++) seen.w[w]=cov->w[w];
    double s=0; long tot=0;
    for(int g=31;g>=1;g--){ int c=0; for(int w=0;w<4;w++){ uint64_t nw=Bg[g].w[w]&~seen.w[w]; c+=__builtin_popcountll(nw); seen.w[w]|=nw; } s+=c*inv[g]; tot+=c; }
    if(tot < NV-cv) return -1; // some uncovered vertex lies in no candidate
    if(s > r + 1e-9) return -2;
  }
  return 1;
}

// Bound 3 (dual ascent), exact integer version. Weights y_v are integers in units of 2^-40.
// Start y_v = floor(2^40 / m(v)); then every load sum_{v in F cap U} y_v <= 2^40 exactly.
// Raise y greedily (vertices with fewest candidates first) keeping all loads <= 2^40.
// Prune if sum y > r * 2^40. Reduced-cost fixing: drop F if load(F) < sum y - (sum of the r-1 largest loads).
static int LPDEPTH=-1; static long lpcalls=0, lpcuts=0; static long rcfdrop=0; static int RCF=1;
#define ONE (1LL<<40)
static long long lastY[NV];
static void emY(const bs*cov,int ones){ int32_t k=0; for(int v=0;v<NV;v++) if(!(cov->w[v>>6]>>(v&63)&1)) k++;
  wr("Y",1); wr(&k,4); for(int v=0;v<NV;v++) if(!(cov->w[v>>6]>>(v&63)&1)){ int64_t y=ones?1:lastY[v]; wr(&y,8);} }
static int *inc=0; static long inccap=0; static long long *slack=0; static long slackcap=0;
static int bound3(long*L,uint8_t*gl,long *np,const bs*cov,int r){ long n=*np;
  bs U; for(int w=0;w<4;w++) U.w[w]=~cov->w[w]; U.w[3]&=(1ULL<<(NV-192))-1;
  int deg[NV]; memset(deg,0,sizeof deg); int mv[NV]; memset(mv,0,sizeof mv); long tot=0;
  for(long k=0;k<n;k++){ const bs*f=&F[L[k]]; int g=gl[k]; for(int w=0;w<4;w++){uint64_t x=f->w[w]&U.w[w]; while(x){int v=w*64+__builtin_ctzll(x); x&=x-1; deg[v]++; if(g>mv[v]) mv[v]=g;}} tot+=g; }
  if(tot>inccap){ inccap=tot*2+1000; inc=realloc(inc,inccap*sizeof(int)); }
  if(n>slackcap){ slackcap=n*2+1000; slack=realloc(slack,slackcap*sizeof(long long)); }
  int st[NV+1]; st[0]=0; for(int v=0;v<NV;v++) st[v+1]=st[v]+deg[v];
  int pos[NV]; for(int v=0;v<NV;v++) pos[v]=st[v];
  long long y[NV]; int nu=0; int ord[NV];
  for(int v=0;v<NV;v++){ y[v]=0; if(U.w[v>>6]>>(v&63)&1){ if(!mv[v]) return 0; y[v]=ONE/mv[v]; ord[nu++]=v; } }
  for(long k=0;k<n;k++){ const bs*f=&F[L[k]]; long long ld=0; for(int w=0;w<4;w++){uint64_t x=f->w[w]&U.w[w]; while(x){int v=w*64+__builtin_ctzll(x); x&=x-1; inc[pos[v]++]=(int)k; ld+=y[v];}} slack[k]=ONE-ld; if(slack[k]<0){fprintf(stderr,"BUG slack\n");exit(1);} }
  for(int i=1;i<nu;i++){int v=ord[i],j=i; while(j>0&&deg[ord[j-1]]>deg[v]){ord[j]=ord[j-1];j--;} ord[j]=v;}
  for(int i=0;i<nu;i++){ int v=ord[i]; long long d=ONE; for(int t=st[v];t<st[v+1];t++){ long long s=slack[inc[t]]; if(s<d) d=s; }
    if(d>0){ y[v]+=d; for(int t=st[v];t<st[v+1];t++) slack[inc[t]]-=d; } }
  long long S=0; for(int i=0;i<nu;i++) S+=y[ord[i]];
  memcpy(lastY,y,sizeof y);
  if(S > (long long)r*ONE) return 2;
  if(RCF){
    long long top[64]; int nt=0, rr=r-1;
    for(long k=0;k<n&&rr>0;k++){ long long ld=ONE-slack[k]; if(nt<rr){ int j=nt++; while(j>0&&top[j-1]<ld){top[j]=top[j-1];j--;} top[j]=ld; }
      else if(ld>top[rr-1]){ int j=rr-1; while(j>0&&top[j-1]<ld){top[j]=top[j-1];j--;} top[j]=ld; } }
    long long T=0; for(int j=0;j<nt;j++) T+=top[j];
    long long thr=S-T; long m=0;
    for(long k=0;k<n;k++){ if(ONE-slack[k] >= thr){ L[m]=L[k]; gl[m]=gl[k]; m++; } }
    rcfdrop+=n-m; *np=m;
    bs un={0}; for(long k=0;k<m;k++) for(int w=0;w<4;w++) un.w[w]|=F[L[k]].w[w];
    for(int w=0;w<4;w++) if((~cov->w[w] & ~un.w[w]) & (w<3?~0ULL:((1ULL<<(NV-192))-1))) return 3;
  }
  return 1;
}
// Common node work: filter, bounds, bound 3 with emission. Returns 1 if the node must branch.
static int node(bs cov,int c,int gprev,long iprev,const long*L,long n,long*mp){
  nodes++; int cv=cnt(&cov);
  if(cv>=TGT){report(c); emE(); return 0;}
  int r=q-c; if(r<=0){ emE(); return 0; }
  long *L2=buf[c]; uint8_t *g2=gbuf[c];
  long m=filter(L,n,&cov,gprev,iprev,L2,g2);
  int b=bounds(L2,g2,m,&cov,r,cv);
  if(b==0){ emY(&cov,1); emE(); return 0; }       // bound 1: weights all 1
  if(b==-1){ emE(); return 0; }                    // a vertex lies in no candidate
  if(b==-2 || c<=LPDEPTH){ lpcalls++; int rc=bound3(L2,g2,&m,&cov,r);
    if(rc==0){ lpcuts++; emE(); return 0; }
    emY(&cov,0);
    if(rc>=2){ lpcuts++; emE(); return 0; }
    if(b==-2){ fprintf(stderr,"CERTFAIL bound 2 without certificate\n"); exit(3); } }
  *mp=m; return 1;
}
static void rec(bs cov,int c,int gprev,long iprev,const long*L,long n){
  long m; if(!node(cov,c,gprev,iprev,L,n,&m)) return;
  long *L2=buf[c]; uint8_t *g2=gbuf[c]; int cv=cnt(&cov), r=q-c; int gmin=(TGT-cv+r-1)/r;
  for(long k=0;k<m;k++){ int g=g2[k]; if(g<gmin) continue; long i=L2[k];
    bs c2; for(int w=0;w<4;w++) c2.w[w]=cov.w[w]|F[i].w[w]; chosen[c]=i;
    emN(i); rec(c2,c+1,g,i,L2,m);
  }
  emE();
}
static void srec(bs cov,int c,int gprev,const long*L,long n,long*H,long nH){
  long m; if(!node(cov,c,gprev,-1,L,n,&m)) return;
  long *L2=buf[c]; uint8_t *g2=gbuf[c]; int cv=cnt(&cov), r=q-c; int gmin=(TGT-cv+r-1)/r;
  long *H2=malloc((nH>0?nH:1)*sizeof(long));
  for(long k=0;k<m;k++){ int g=g2[k]; if(g<gmin) continue; long i=L2[k];
    int isrep=1; for(long h=0;h<nH&&isrep;h++){bs y; img(G+H[h]*NV,&F[i],&y); long j=findfam(&y); if(j<0){fprintf(stderr,"BUG image\n");exit(1);} if(j<i) isrep=0;}
    if(!isrep) continue;
    if(c+1==SPLITLEVEL){ if((splitcount++)%NPARTS!=PART){ emS(i); continue; } }
    bs c2; for(int w=0;w<4;w++) c2.w[w]=cov.w[w]|F[i].w[w]; chosen[c]=i;
    long before=nodes; emN(i);
    if(c+1<DMAX){ long n2=0; for(long h=0;h<nH;h++){bs y; img(G+H[h]*NV,&F[i],&y); if(!cmpbs(&y,&F[i])) H2[n2++]=H[h];} srec(c2,c+1,g,L2,m,H2,n2); }
    else rec(c2,c+1,g,-1,L2,m);
    if(c+1==SPLITLEVEL){fprintf(stderr,"  split #%ld (level %d) fam %ld size %d gain %d: nodes %ld\n",splitcount-1,c+1,i,sz[i],g,nodes-before);fflush(stderr);}
    if(c==1){fprintf(stderr," level2 rep %ld size %d gain %d: cumulative nodes %ld\n",i,sz[i],g,nodes);fflush(stderr);}
  }
  free(H2); emE();
}
static void addperm(const int*p,int comp){ uint8_t *e=G+NG*NV; for(int v=0;v<NV;v++){int a=vmask[v],im=0;for(int t=0;t<10;t++)if(a>>t&1)im|=1<<p[t]; if(comp)im^=1023; e[v]=vidx[im];} NG++; }
static int perms5[120][5],np5=0; static void gen5(int*a,int k){ if(k==5){memcpy(perms5[np5++],a,5*sizeof(int));return;} for(int i=k;i<5;i++){int t=a[k];a[k]=a[i];a[i]=t;gen5(a,k+1);t=a[k];a[k]=a[i];a[i]=t;} }
int main(int argc,char**argv){
  if(getenv("PROBE")){PROBE=atoi(getenv("PROBE")); srandom(getenv("SEED")?atoi(getenv("SEED")):1);}
  q=atoi(argv[1]); int mode=atoi(argv[2]); DMAX=atoi(argv[3]); if(argc>5){PART=atoi(argv[4]);NPARTS=atoi(argv[5]);} if(argc>6) SPLITLEVEL=atoi(argv[6]);
  if(getenv("RCF")) RCF=atoi(getenv("RCF")); if(getenv("LPDEPTH")) LPDEPTH=atoi(getenv("LPDEPTH"));
  for(int k=1;k<32;k++) inv[k]=1.0/k;
  int n=0; for(int m=0;m<1024;m++) if(__builtin_popcount(m)==5){vidx[m]=n;vmask[n++]=m;}
  FILE*f=fopen("fams.bin","rb"); fseek(f,0,SEEK_END); NF=ftell(f)/sizeof(bs); rewind(f);
  F=malloc(NF*sizeof(bs)); if(fread(F,sizeof(bs),NF,f)!=NF) return 1; fclose(f);
  qsort(F,NF,sizeof(bs),cmpsz); sz=malloc(NF*sizeof(int)); for(long i=0;i<NF;i++) sz[i]=cnt(&F[i]);
  for(int s=0;s<32;s++){prefix[s]=0; for(long i=0;i<NF;i++) if(sz[i]>=s) prefix[s]=i+1;}
  for(int d=0;d<=q+1;d++){buf[d]=malloc(NF*sizeof(long)); gbuf[d]=malloc(NF);}
  long first=(mode==0)?0:prefix[22];
  G=malloc((long)60000*NV); NG=0;
  int base[5]={0,1,2,3,4}; gen5(base,0);
  if(mode==0){
    int S=-1; for(int v=0;v<NV;v++) if(F[0].w[v/64]>>(v%64)&1){int ok=1; for(int u=0;u<NV;u++) if(F[0].w[u/64]>>(u%64)&1) if(__builtin_popcount(vmask[u]&vmask[v])<4) ok=0; if(ok) S=vmask[v];}
    int a[5],b[5],na=0,nb=0; for(int t=0;t<10;t++) if(S>>t&1) a[na++]=t; else b[nb++]=t;
    for(int x=0;x<120;x++) for(int y=0;y<120;y++){ int p[10],p2[10];
      for(int i=0;i<5;i++){p[a[i]]=a[perms5[x][i]]; p[b[i]]=b[perms5[y][i]]; p2[a[i]]=b[perms5[y][i]]; p2[b[i]]=a[perms5[x][i]];}
      addperm(p,0); addperm(p2,1); }
    lo=0;
  } else {
    int all=1023, any=0; for(int v=0;v<NV;v++) if(F[first].w[v/64]>>(v%64)&1){all&=vmask[v]; any|=vmask[v];}
    int T = (__builtin_popcount(all)==3)? all : (1023^any);
    int a[3],b[7],na=0,nb=0; for(int t=0;t<10;t++) if(T>>t&1) a[na++]=t; else b[nb++]=t;
    int pa[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}}; int pb[7]={0,1,2,3,4,5,6};
    do { for(int x=0;x<6;x++){int p[10]; for(int i=0;i<3;i++)p[a[i]]=a[pa[x][i]]; for(int i=0;i<7;i++)p[b[i]]=b[pb[i]]; addperm(p,0);}
      int i=5; while(i>=0&&pb[i]>pb[i+1])i--; if(i<0)break; int j=6; while(pb[j]<pb[i])j--; int t=pb[i];pb[i]=pb[j];pb[j]=t; for(int l=i+1,r=6;l<r;l++,r--){t=pb[l];pb[l]=pb[r];pb[r]=t;} } while(1);
    lo=prefix[22];
  }
  for(long h=0;h<NG;h++){bs y; img(G+h*NV,&F[first],&y); if(cmpbs(&y,&F[first])){fprintf(stderr,"element %ld does not fix F0\n",h);return 1;}}
  fprintf(stderr,"group order %ld, DMAX %d, target %d, part %d/%d at level %d\n",NG,DMAX,TGT,PART,NPARTS,SPLITLEVEL); fflush(stderr);
  long *H=malloc(NG*sizeof(long)); for(long h=0;h<NG;h++) H[h]=h;
  long *L0=malloc(NF*sizeof(long)); long n0=0; for(long i=lo;i<NF;i++) if(i!=first) L0[n0++]=i;
  static char obuf[1<<24]; setvbuf(stdout,obuf,_IOFBF,sizeof obuf);
  { int32_t hd[3]={q,mode,DMAX}; wr("KGC1",4); wr(hd,12); }
  bs cov=F[first]; chosen[0]=first; emN(first);
  srec(cov,1,sz[first],L0,n0,H,NG); fflush(stdout);
  fprintf(stderr,"q=%d mode=%d DMAX=%d nodes=%ld solutions=%ld lpcalls=%ld lpcuts=%ld LPDEPTH=%d rcfdrop=%ld\n",q,mode,DMAX,nodes,sols,lpcalls,lpcuts,LPDEPTH,rcfdrop); if(PROBE) fprintf(stderr,"PROBE %d: subtrees %ld, estimated nodes below DMAX %.3e, cost %.3e\n",PROBE,nleaf,GEST,GCOST); if(PROBE) for(int d=0;d<20;d++) if(GD[d]>0) fprintf(stderr," depth %d: nodes %.3e cost %.3e\n",d,GD[d],GC[d]);
}
