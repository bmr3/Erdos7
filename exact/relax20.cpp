// Independent audit of the relaxed first-stage ceilings. Based on coarse16.cpp.
// The first 41 planes of two are the original coupled maxima.
// The next 41 retain just the common branch across layers.
// The only specific feature of stage 0 is x <= 4, so every u>0
// layer is independent of the final horizontal code.
#include <algorithm>
#include <array>
#include <vector>
#include <cassert>
#include <cstdint>
using namespace std;
namespace relax20 {
using I=int64_t;
constexpr int M=280, K=41, L=48;
struct alignas(64) Vec { I v[L]; };
using Table=array<Vec,M>;
static inline void add(Vec &a,const Vec &b,I w){
 for(int k=0;k<L;k++)a.v[k]+=w*b.v[k];
}
template<int S,int C>
static void merge(const Table &a,Table &b) {
 for(int g=0;g<M;g+=S*C)for(int s=g;s<g+S;s++){
   Vec tmp=a[s];
   for(int i=1;i<C;i++)for(int k=0;k<L;k++)tmp.v[k]=max(tmp.v[k],a[s+i*S].v[k]);
   for(int i=0;i<C;i++)b[s+i*S]=tmp;
 }
}
static I pw(int b,int e){I t=1;while(e-->0)t*=b;return t;}
extern "C" void relax20_scan(int n,int U,int V,int K0,const I* mark,
 const I* x0,const I* y0,const I* price,I* result,I* two){
 assert(K==K0&&U==12&&V==9&&n<=17);
 vector<Vec> pr(n*200);
 for(int i=0;i<n*200;i++)for(int k=0;k<K;k++)pr[i].v[k]=price[(k*200*n)+i];
 vector<Table> score(174); vector<Vec> layer(348);
 vector<Table> A(8);
 vector<int> load(M*n);
 for(int u=0;u<U;u++)for(int v=0;v<V;v++){
   int one=(1+u)*(1+v);
   for(int i=0;i<M*n;i++)
      load[i]=(1+mark[i]+(1+u)*mark[M*n+i]+(1+v)*(mark[2*M*n+i]+mark[3*M*n+i]))*n+i%n;
   I baseDen=(u?pw(3,u+1):6)*(v?pw(5,v+1):20);
   I den=baseDen*(1+u)*(1+v)*(1+v);
   for(int r=0;r<(u?1:5);r++)for(int q=0;q<(v?1:28);q++){
     I w[20];
     for(int i=0;i<n;i++){
       assert(x0[n*r+i]<=4);
       w[i]=(u?2:4-x0[n*r+i])*(v?4:16-y0[n*q+i]);
     }
     auto &sc=score[u?(v?173:145+q):(v?140+r:28*r+q)];
     for(int b=0;b<M;b++){
        Vec sum{},gain{};
        for(int i=0;i<n;i++){
          int idx=load[b*n+i];
          assert(idx>=0 && idx+one*n<200*n);
          auto &x=pr[idx],&y=pr[idx+one*n];
          for(int k=0;k<L;k++){
            sum.v[k]+=w[i]*x.v[k];
            gain.v[k]=max(gain.v[k],w[i]*(y.v[k]-x.v[k]));
          }
        }
        for(int k=0;k<L;k++)A[0][b].v[k]=sum.v[k]+gain.v[k];
     }
     // Maximize the unprojected mark separately at each layer.
     Vec best[2]{};
     for(int b=0;b<M;b++)for(int k=0;k<K;k++)
       best[b/140].v[k]=max(best[b/140].v[k],A[0][b].v[k]);
     for(int h=0;h<2;h++)for(int k=0;k<K;k++)
       best[h].v[k]=(best[h].v[k]+baseDen-1)/baseDen;
     // In parallel, compute the original coupled maxima.
     if(u)merge<28,5>(A[0],A[1]);
     if(v)for(int h=0;h<(u?2:1);h++){
       merge<7,4>(A[h],A[h+2]);
       merge<1,7>(A[h],A[h+4]);
       merge<1,7>(A[h+2],A[h+6]);
     }
     for(int b=0;b<M;b++){
       Vec t=A[0][b];
       if(u)add(t,A[1][b],u);
       if(v){
         add(t,A[2][b],v);add(t,A[4][b],v);add(t,A[6][b],v*v);
         if(u){add(t,A[3][b],u*v);add(t,A[5][b],u*v);add(t,A[7][b],u*v*v);}
       }
       for(int k=0;k<K;k++){
         I rounded=(t.v[k]+den-1)/den;
         assert(rounded<=best[b/140].v[k]);
         sc[b].v[k]+=rounded;
       }
     }
     for(int h=0;h<2;h++)add(layer[174*h+(u?(v?173:145+q):(v?140+r:28*r+q))],best[h],1);
   }
 }
 for(int j=0;j<140;j++){
    for(int k=0;k<K;k++){
      I z=0;
      for(int h: {0,174}){
        I y=layer[h+j].v[k]+layer[h+140+j/28].v[k]+layer[h+145+j%28].v[k]+layer[h+173].v[k];
        z=max(z,y);
      }
      two[(41+k)*140+j]=z;
    }
    Vec top{};
    for(int b=0;b<M;b++){
      Vec z=score[j][b]; add(z,score[140+j/28][b],1); add(z,score[145+j%28][b],1);add(z,score[173][b],1);
      for(int k=0;k<K;k++){
         if(k==0)result[j*M+b]=z.v[k];
         top.v[k]=max(top.v[k],z.v[k]);
      }
    }
    for(int k=0;k<K;k++)two[k*140+j]=top.v[k];
    I extra=0;
    for(int k=1;k<K;k++)extra+=top.v[k];
    for(int b=0;b<M;b++)result[j*M+b]+=extra;
 }
}
}
