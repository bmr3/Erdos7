// Inputs constructed by soporte.py. Integer bounds in the accompanying note.
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
using namespace std;
using I=int64_t;
constexpr int M=280;
constexpr int D[3]={28,7,1}, N[3]={5,4,7};
using Arr=array<I,M>;
static I pw(int b,int e){I t=1;while(e-->0)t*=b;return t;}
static void mx(Arr &a,int ax){
 int step=D[ax], len=N[ax]*step;
 for(int k=0;k<M;k+=len)for(int t=k;t<k+step;t++){
     I m=0;
     for(int j=t;j<k+len;j+=step)m=max(m,a[j]);
     for(int j=t;j<k+len;j+=step)a[j]=m;
 }
}
// price[k][x][i] in units 1e-9, x<200. x0,y0 are integer deletions.
extern "C" void prior(int n,int U,int V,int K,const I* mark,
 const I* x0,const I* y0,const I* price,I* result,I* two){
 vector<Arr> score(140);
 vector<int> load(M*n);
 for(int k=0;k<K;k++){
   for(auto& z:score) z.fill(0);
   for(int u=0;u<U;u++)for(int v=0;v<V;v++){
     int one=(1+u)*(1+v);
     for(int i=0;i<M*n;i++)
        load[i]=1+mark[i]+(1+u)*mark[M*n+i]+(1+v)*(mark[2*M*n+i]+mark[3*M*n+i]);
     I den=(u==1?18:u?pw(3,u+1):6)*(v?pw(5,v+1):20)*(1+u)*(1+v)*(1+v);
     for(int r=0;r<(u>1?1:5);r++)for(int q=0;q<(v?1:28);q++){
       I w[20];
       for(int i=0;i<n;i++)
         w[i]=(u==1?4-3*max(I(0),x0[n*r+i]-4):u?2:max(I(0),4-x0[n*r+i]))*(v?4:16-y0[n*q+i]);
       Arr a,tmp,t{};
       for(int b=0;b<M;b++){
          I sum=0,gain=0;
          for(int i=0;i<n;i++){
             I val=price[load[b*n+i]*n+i];
             sum+=w[i]*val;
             gain=max(gain,w[i]*(price[(load[b*n+i]+one)*n+i]-val));
          }
          a[b]=sum+gain;
       }
       for(int mask=0;mask<8;mask++){
          int mult=(mask&1?u:1)*(mask&2?v:1)*(mask&4?v:1);
          if(!mult)continue;
          tmp=a;
          for(int h=0;h<3;h++)if(mask&(1<<h))mx(tmp,h);
          for(int b=0;b<M;b++)t[b]+=mult*tmp[b];
       }
       for(int b=0;b<M;b++)t[b]=(t[b]+den-1)/den;
       for(int rr=r;rr<(u>1?5:r+1);rr++)for(int qq=q;qq<(v?28:q+1);qq++){
          auto& z=score[28*rr+qq];
          for(int b=0;b<M;b++)z[b]+=t[b];
       }
     }
   }
   for(int j=0;j<140;j++){
      auto& z=score[j];
      copy(z.begin(),z.end(),two+(k*140+j)*M);
      if(k==0)copy(z.begin(),z.end(),result+j*M);
      else {
         I m=*max_element(z.begin(),z.end());
         for(int b=0;b<M;b++)result[j*M+b]+=m;
      }
   }
   price+=200*n;
 }
}
