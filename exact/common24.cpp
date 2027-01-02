// Stand-alone check of the first-stage common-mark costs. The input contains
// just the four 39-profile price tables and the selected (group,profile,
// vertex) keys. No layer maxima and no proposed bills are read.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I = int64_t;
constexpr I S = 1000000000;
constexpr int N = 280;
constexpr int R = 39;
constexpr int H = 141;
I prices[R][4][H];
constexpr int shape[6][3] = {{0,2,0},{0,2,1},{1,0,0},{1,0,1},{1,2,1},{0,0,1}};
struct Coord { int b,r,c,t; };
Coord unpack(int j) {return {j/140, (j/28)%5, (j/7)%4, j%7};}
struct Cell { Coord z; const I *tariff; int w0, w1; };
I power(int p,int n) { I z=1; while(n--)z*=p; return z; }
I ceilDiv(I x,I d) {assert(x>=0 && d>0); return x/d + (x%d!=0);}
struct Layer {int u,v; I massInv;};
using Scores=array<I,N>;
struct Result {
    Scores cost{};
    array<Scores,4> parts{};
    Scores needed{};   // length of sufficient common prefix in a fixed order
    array<I,2> free{};
};
// A star denotes one of the three coordinates chosen independently of the
// primary mark by the representative construction. Compute all eight boxes
// of suprema directly, without successive projections.
Result compute(int group,int lane,int vertex,I budget, const vector<Layer>& order) {
    auto [removed, delrow, delcol] = shape[group/560];
    Coord w=unpack(group%560/2), p=unpack(vertex);
    vector<Cell> G;
    for(int r=0;r<5;r++)for(int c=0;c<4;c++) {
        int b=(r>=2);
        if ((b==removed && c==0) || (r==delrow && c==delcol))continue;
        int t=4*b+c-(4*b+c>4*removed);
        int h=(w.b==b)+(w.r==r)+(w.c==c)+(w.t==t);
        int a=(group%2==0 || h<=1)?3:4-h;
        assert(0<=a && a<4 && 0<=t && t<7);
        G.push_back({{b,r,c,t},prices[lane][a],4-3*(r==p.r),16-5*((c==p.c)+(t==p.t))});
    }
    assert(G.size()==16 || G.size()==17);
    Result ans;
    array<Scores,108> savings;
    assert(order.size()==108);
    for(int l=0;l<108;l++) {
        auto [u,v,unused]=order[l];
        int U=u+1,V=v+1,D=U*V;
        I d=(u?power(3,U):6)*(v?power(5,V):20);
        // For u=1 the factor 4/18 has been cancelled to 2/9.
        I best[2][6][5][8]{};
        for(int j=0;j<N;j++) {
            auto [b,r,c,t]=unpack(j);
            I base=0,gain=0;
            for(auto& e:G) {
                auto z=e.z;
                int n=1+(b==z.b)+U*(r==z.r)+V*((c==z.c)+(t==z.t));
                assert(n+D<H);
                int weight=(u?2:e.w0)*(v?4:e.w1);
                base+=weight*e.tariff[n];
                gain=max(gain,weight*(e.tariff[n+D]-e.tariff[n]));
            }
            for(int x:{r,5})for(int y:{c,4})for(int z:{t,7}){
                I& upper=best[b][x][y][z];
                upper=max(upper,base+gain);
            }
        }
        for(int b=0;b<2;b++){
            I uncoupled=ceilDiv(best[b][5][4][7],d);
            ans.free[b]+=uncoupled;
            for(int j=140*b;j<140*(b+1);j++) {
                auto q=unpack(j);
                I total=0;
                for(int x:{q.r,5})for(int y:{q.c,4})for(int z:{q.t,7}){
                    I m=(x==5?u:1)*(y==4?v:1)*(z==7?v:1);
                    total+=m*best[b][x][y][z];
                }
                I exact=ceilDiv(total,d*U*V*V);
                assert(exact<=uncoupled);
                ans.cost[j]+=exact;
                ans.parts[2*(u>0)+(v>0)][j]+=exact;
                savings[l][j]=uncoupled-exact;
            }
        }
    }
    for(int j=0;j<N;j++) {
        I top=ans.free[j/140];
        int k=0;
        while(k<108 && top>budget){top-=savings[k][j];++k;}
        assert(ans.cost[j]<=top && top<=budget);
        ans.needed[j]=k;
    }
    return ans;
}
int main() {
    static_assert((18*64*400*S+531441LL*1953125)*972<INT64_MAX);
    static_assert(108*18*64*400*S<INT64_MAX);
    ios::sync_with_stdio(false); cin.tie(nullptr);
    for(auto& lane:prices)for(auto& row:lane) {
        for(auto& p:row){cin>>p;assert(cin && 0<=p && p<=400*S);}
        assert(is_sorted(row,row+H));
    }
    vector<Layer> order;
    for(int u=0;u<12;u++)for(int v=0;v<9;v++)
        order.push_back({u,v,power(3,u)*power(5,v)});
    sort(order.begin(),order.end(),[](Layer a,Layer b){return a.massInv<b.massInv;});
    int g,r,p; I limit;
    while(cin>>g>>r>>p>>limit){
        assert(0<=g && g<3360 && 0<=r && r<R && 0<=p && p<140 && 0<=limit && limit<(1LL<<32));
        auto a=compute(g,r,p,limit,order);
        cout<<g<<' '<<r<<' '<<p<<' '<<limit<<' '<<a.free[0]<<' '<<a.free[1];
        for(int j=0;j<N;j++)cout<<' '<<a.cost[j]<<' '<<a.needed[j];
        for(int j=0;j<N;j++)for(auto& row:a.parts)cout<<" "<<row[j];
        cout<<'\n';
    }
    assert(cin.eof());
}
