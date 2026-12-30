#include <algorithm>
#include <array>
#include <vector>
#include <cstdint>
using namespace std;
using I=int64_t;
constexpr int M=280;
using Arr=array<I,M>;
static I pw(int b,int e){I t=1;while(e-->0)t*=b;return t;}
// Upper bounds conditional on the four primary positions and a fixed singleton.
using Vec=array<I,20>;
struct Cache {bool ready=false; Vec z{};};
extern "C" void improve(int n,int U,int V,int K,const I* mark,
 const I* x0,const I* y0,const I* price,I* result,const I* score,
 int pos,const I* cut, int special, I* second){
 vector<int> base(n*M);
 for(int i=0;i<n*M;i++)base[i]=1+mark[i]+mark[M*n+i]+mark[2*M*n+i]+mark[3*M*n+i];
 for(int k=0;k<K;k++,price+=200*n,score+=140*M){
   vector<Cache> cache(175*M);
   for(int h=0;h<140;h++){
    if(result[h]<=cut[h])continue;
    int r=h/28,q=h%28;
    auto sc=score+h*M;
    if(k<8 && ((1<<k)&special))copy(sc,sc+M,second+(k*140+h)*M);
    int idx[M],num=k?M:1;
    if(!k)idx[0]=pos; else{
     for(int i=0;i<M;i++)idx[i]=i;
     sort(idx,idx+M,[sc](int i,int j){return sc[i]>sc[j];});
    }
    I best=0;
    for(int a=0;a<num;a++){
      int b=idx[a];
      if(sc[b]<=best && !(k<8 && ((1<<k)&special)))break;
      Vec value{};
      for(int kind=0;kind<4;kind++){
        bool up=kind&1, vp=kind&2;
        Cache local;
        Cache &entry=kind?cache[175*b+(kind==3?145+r:kind==1?h:140+r)]:local;
        if(!entry.ready){
          entry.ready=true;
          I w[20];
          for(int i=0;i<n;i++)w[i]=(up?2:max(I(0),4-x0[n*r+i]))*(vp?4:16-y0[n*q+i]);
          for(int u=up;u<(up?U:1);u++)for(int v=vp;v<(vp?V:1);v++){
           int d=(1+u)*(1+v);
           if(u==1||u==2)for(int i=0;i<n;i++) w[i]=(u==1?4-3*max(I(0),x0[n*r+i]-4):2)*(vp?4:16-y0[n*q+i]);
           I den=(u==1?18:u?pw(3,u+1):6)*(v?pw(5,v+1):20);
           Vec mx{};
           for(int t=0;t<(up?5:1);t++)for(int l=0;l<(vp?28:1);l++){
             int offset=(28*t+l)*n;
             I add[20],all[20],maxAdd=0,sum=0;
             for(int i=0;i<n;i++){
               int y=offset+i;
               int z=base[b*n+i]+u*mark[M*n+y]+v*(mark[2*M*n+y]+mark[3*M*n+y]);
               const I *ptr=price+z*n+i;
               sum+=w[i]*ptr[0];
               add[i]=w[i]*(ptr[n]-ptr[0]);
               all[i]=w[i]*(ptr[d*n]-ptr[0]);
               maxAdd=max(maxAdd,w[i]*(ptr[(d-1)*n]-ptr[0]));
             }
             for(int i=0;i<n;i++)mx[i]=max(mx[i],sum+max(all[i],add[i]+maxAdd));
           }
           for(int i=0;i<n;i++)entry.z[i]+=(mx[i]+den-1)/den;
          }
        }
        for(int i=0;i<n;i++)value[i]+=entry.z[i];
      }
      I upper=min(sc[b],*max_element(value.begin(),value.begin()+n));
      best=max(best,upper);
      if(k<8 && ((1<<k)&special))second[(k*140+h)*M+b]=upper;
    }
    result[h]-=sc[idx[0]]-best;
    if(k<8 && ((1<<k)&special))for(int b=0;b<M;b++)second[(k*140+h)*M+b]=min(second[(k*140+h)*M+b],best);
   }
 }
}
