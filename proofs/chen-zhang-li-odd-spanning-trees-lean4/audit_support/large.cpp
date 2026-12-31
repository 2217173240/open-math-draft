// clang++ -std=c++17 -O2 large.cpp -o large && ./large
// Independent rooted-subset recurrence, no clique-forest completion.
// R[S] contains roots of trees on S in which each nonroot has evenly
// many children. The root has |S|-1 children modulo two. Remove one
// whole child branch (always odd order); conversely attach such a branch.
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using Mask=unsigned;
using Adj=array<Mask,12>;
int n,k;
long long maps,yes,no,checkedEdges;
Mask b(int i){return 1u<<i;}
int first(Mask x){assert(x);return __builtin_ctz(x);}
void join(Adj& G,int u,int v){G[u]|=b(v);G[v]|=b(u);}
bool test(const Adj& G){
    int N=n+k;Mask all=b(N)-1;
    assert(N<=12 && N%2==0);
    vector<Mask> R(all+1),nbr(all+1);
    for(Mask s=1;s<=all;s++){
        nbr[s]=nbr[s&(s-1)]|G[first(s)];
        if(!(s&(s-1))){R[s]=s;continue;}
        for(Mask a=(s-1)&s;a;a=(a-1)&s){
            if(!__builtin_parity(a))continue;
            R[s]|=R[s^a]&nbr[R[a]];
            if(R[s]==s)break;
        }
    }
    Adj marks={};
    for(Mask a=1;a<all;a++)if(__builtin_parity(a))
        for(Mask u=R[a];u;u&=u-1)marks[first(u)]|=R[all^a]&G[first(u)];
    bool ok=true;
    for(int u=0;u<N;u++){
        checkedEdges+=__builtin_popcount(G[u]);
        if(marks[u]!=G[u])ok=false;
    }
    return ok;
}
bool assignments(const Adj& G,int x,int maxUsed){
    if(x==n){maps++;return test(G);}
    bool all=true;
    // One representative per partition into attachment fibres. All
    // individual edges of the resulting graph are still tested.
    for(int d=0;d<k&&d<=maxUsed+1;d++){
        Adj J=G;join(J,x,n+d);
        all&=assignments(J,x+1,max(maxUsed,d));
    }
    return all;
}
int main(){
    for(n=0;n<=4;n++){
        k=n+4;
        for(Mask h=0;h<b(n*(n-1)/2);h++){
            Adj H={};int j=0;
            for(int x=0;x<n;x++)for(int y=x+1;y<n;y++,j++)if(h&b(j))join(H,x,y);
            bool k2=false;
            for(int x=0;x<n;x++)if(__builtin_popcount(H[x])==1&&H[first(H[x])]==b(x))k2=true;
            for(int x=n;x<n+k;x++)for(int y=x+1;y<n+k;y++)join(H,x,y);
            bool got=assignments(H,0,-1);
            assert(got!=k2);if(got)yes++;else no++;
        }
        printf("through n=%d k=n+4 good=%lld bad=%lld maps=%lld undirected marks=%lld\n",n,yes,no,maps,checkedEdges/2);
    }
    for(n=1;n<=5;n++){
        k=n+2;Adj G={};
        for(int x=n;x<n+k;x++)for(int y=x+1;y<n+k;y++)join(G,x,y);
        assert(!assignments(G,0,-1));
    }
    printf("Five n+2 edgeless failures verified. Total maps=%lld marks=%lld PASS\n",maps,checkedEdges/2);
}
