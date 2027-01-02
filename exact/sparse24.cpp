// Find the smallest sufficient set of common layers for each retained
// mark. Verify the selected upper bounds with a second projection method.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I=int64_t;
constexpr int H=141;
constexpr int M=140;
constexpr int L=108;
constexpr I S=1000000000;
I prices[39][4][H];
using Layer=array<I,M>;
using Data=array<Layer,L>;
struct Cell {
    int branch,row,col,block;
    const I *tariff;
    int horizontal,vertical;
};
I power(int p,int n){I t=1;for(int i=0;i<n;++i)t*=p;return t;}
I up(I z,I d){return z/d+(z%d!=0);}
int tag(int r,int c,int t){return 28*r+7*c+t;}
vector<Cell> grid(int g,int lane,int p){
    constexpr int frames[6][3]={{0,2,0},{0,2,1},{1,0,0},{1,0,1},{1,2,1},{0,0,1}};
    auto [drop,i,j]=frames[g/560];
    int w=g/2%280;
    vector<Cell> result;
    int bindex=-1;
    for(int b=0;b<2;b++)for(int c=0;c<4;c++){
        if(b==drop && c==0)continue;
        ++bindex;
        for(int r=0;r<5;r++){
            if((r>=2)!=b || (r==i && c==j))continue;
            int h=(w/140==b)+(w/28%5==r)+(w/7%4==c)+(w%7==bindex);
            int a=(g%2 && h>=2)?4-h:3;
            result.push_back({b,r,c,bindex,prices[lane][a],
                             4-3*(p/28==r),16-5*(p/7%4==c)-5*(p%7==bindex)});
        }
    }
    assert(result.size()==16 || result.size()==17);
    return result;
}
I den(int l){
    int u=l/9,v=l%9;
    return (u==0?6:u==1?18:power(3,u+1))*(v?power(5,v+1):20);
}
// The three directions are row, column, block. Projection number s
// forgets the mark's coordinates in the set of bits s.
I factor(int l,int s) {
    int u=l/9,v=l%9;
    return (s&1?u:1)*(s&2?v:1)*(s&4?v:1);
}
I divisor(int l){return den(l)*(1+l/9)*(1+l%9)*(1+l%9);}
Layer candidates(const vector<Cell>& cells,int b,int l){
    Layer a{};
    int u=l/9,v=l%9;
    for(int r=0;r<5;r++)for(int c=0;c<4;c++)for(int t=0;t<7;t++){
        I base=0,bonus=0;
        for(auto z:cells){
            int n=1+(z.branch==b)+(u+1)*(z.row==r)+(v+1)*((z.col==c)+(z.block==t));
            int m=n+(u+1)*(v+1);
            assert(m<H);
            int w=(u==0?z.horizontal:u==1?4:2)*(v==0?z.vertical:4);
            base+=w*z.tariff[n];
            bonus=max(bonus,w*(z.tariff[m]-z.tariff[n]));
        }
        a[tag(r,c,t)]=base+bonus;
    }
    return a;
}
// Generator. Maximize along one additional axis at a time.
Layer discounts(const Layer& a,int l,I freeCost){
    Layer cost{};
    Layer projected[8];
    projected[0]=a;
    for(int s=0;s<8;s++){
        if(!factor(l,s))continue;
        if(s!=0){
            const int h=s&-s, stride=h==1?28:h==2?7:1, width=h==1?5:h==2?4:7;
            for(int i=0;i<M;i++){
                int start=i-(i/stride%width)*stride;
                I peak=0;
                for(int q=0;q<width;q++)peak=max(peak,projected[s-h][start+q*stride]);
                projected[s][i]=peak;
            }
        }
        for(int i=0;i<M;i++)cost[i]+=factor(l,s)*projected[s][i];
    }
    for(auto& z:cost){z=freeCost-up(z,divisor(l));assert(z>=0);}
    return cost;
}
// Verifier. Bucket each candidate by its exact set of mismatches and
// accumulate subset maxima. This only runs at the selected layer indices.
I direct(const Layer& a,int l,int x){
    I highest[8]{};
    for(int y=0;y<M;y++){
        int d=(x/28!=y/28)+2*(x/7%4!=y/7%4)+4*(x%7!=y%7);
        highest[d]=max(highest[d],a[y]);
    }
    I sum=0;
    for(int s=0;s<8;s++){
        I value=0;
        for(int d=0;d<8;d++)if((s&d)==d)value=max(value,highest[d]);
        sum+=value*factor(l,s);
    }
    return up(sum,divisor(l));
}
void check(int g,int r,int p,I budget,int b,const vector<int>& marks){
    const auto cells=grid(g,r,p);
    Data a,save;
    I freeCost[L],upper=0;
    for(int l=0;l<L;l++){
        a[l]=candidates(cells,b,l);
        freeCost[l]=up(*max_element(a[l].begin(),a[l].end()),den(l));
        upper+=freeCost[l];
    }
    if(upper>budget)for(int l=0;l<L;l++)save[l]=discounts(a[l],l,freeCost[l]);
    for(int x:marks){
        I total=upper;
        array<int,L> rank;
        iota(rank.begin(),rank.end(),0);
        if(total>budget)sort(rank.begin(),rank.end(),[&](int i,int j){
            return save[i][x]!=save[j][x]? save[i][x]>save[j][x] : i<j;
        });
        array<uint64_t,2> mask{};
        int k=0;
        while(total>budget){
            assert(k<L);
            int l=rank[k++];
            assert(save[l][x]>0);
            total-=save[l][x];
            mask[l/64]|=uint64_t{1}<<(l%64);
        }
        // A dual witness rules out every smaller successful mask.
        I threshold=k?save[rank[k-1]][x]:0;
        I excess=0;
        if(k){
            for(int l=0;l<L;l++)excess+=max(I{0},save[l][x]-threshold);
            assert((k-1)*threshold+excess < upper-budget);
        }
        I verified=0;
        for(int l=0;l<L;l++)verified+=((mask[l/64]>>(l%64))&1)?direct(a[l],l,x):freeCost[l];
        assert(verified==total && verified<=budget);
        cout<<g<<' '<<r<<' '<<p<<' '<<b*M+x<<' '<<budget<<' '<<upper<<' '<<verified<<' '<<k<<' '<<mask[0]<<' '<<mask[1]<<' '<<threshold<<' '<<excess<<'\n';
    }
}
int main(){
    static_assert(18*64*400*S*972<INT64_MAX);
    static_assert(18*64*400*S*108<INT64_MAX);
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(auto& i:prices)for(auto& j:i){
        for(auto& k:j){cin>>k;assert(cin && 0<=k && k<=400*S);}
        assert(is_sorted(j,j+H));
    }
    int g,r,p,n; I budget;
    while(cin>>g>>r>>p>>budget>>n){
        assert(0<=g && g<3360 && 0<=r && r<39 && 0<=p && p<M && 0<=budget && budget<(1LL<<32));
        assert(0<n && n<=M);
        vector<int> marks(n);
        for(int& x:marks){cin>>x;assert(cin && 0<=x && x<M);}
        for(int b=0;b<2;b++)check(g,r,p,budget,b,marks);
    }
    assert(cin.eof());
}
