// clang++ -std=c++17 -O2 odd_check.cpp -o odd_check && ./odd_check
// One thread. No solver imports, Prüfer words, reverse-pair recursion or tree library.
// N<=8. Enumerate ALL sets of N-1 edges on K_N meeting the parity equations,
// then test connectivity. The edge star at N-1 is the parity pivot set.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t; using LL=long long;
static U bit(int x){return 1u<<x;}
static int pc(U a){return __builtin_popcount(a);}
static int low(U a){assert(a); return __builtin_ctz(a);}
using Vec=array<U,8>;
int N,n,k;
U edge[8][8], leftMask, crossMask, rightMask, outside, clique;
int end1[28],end2[28],M,L;
vector<U> trees;
LL cases=0,singles=0,outGraphs=0,good=0,strict=0,atBudget=0,m1=0,fail1=0,slack=0;
LL repeated=0,portless=0,cyclic=0,twoswitch=0,suffX=0,suffH=0,boundEq=0,large=0;
LL yes[3]={},no[3]={},on[3]={},off[3]={};
U flood(const Vec& adj,U seed,U allowed){
    U s=seed,front=seed;
    while(front){
        int i=low(front);front^=bit(i);
        U delta=(adj[i]&allowed)&~s;
        s|=delta;front|=delta;
    }
    return s;
}
Vec graph(U E) {
    Vec a={};
    while(E){int j=low(E); E&=E-1;int x=end1[j],y=end2[j];a[x]|=bit(y);a[y]|=bit(x);}
    return a;
}
void labels(){
    M=0;leftMask=crossMask=rightMask=0;
    outside=bit(n)-1;clique=(bit(N)-1)^outside;
    for(int type=0;type<3;type++){
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
            int t=(i>=n)+(j>=n);if(type!=t)continue;
            end1[M]=i;end2[M]=j;edge[i][j]=edge[j][i]=bit(M);
            (type==0?leftMask:type==1?crossMask:rightMask)|=bit(M++);
        }
        if(type==0)L=M;
    }
}
void build(){
    trees.clear();
    int z=N-1,B=z*(z-1)/2;
    if(N%2)return;
    for(U S=0;S<bit(B);S++){
        if(pc(S)>=N)continue;
        U p=bit(z)-1,E=0;int a=0;
        for(int i=0;i<z;i++)for(int j=i+1;j<z;j++,a++)if(S&bit(a)){
            E|=edge[i][j]; p^=bit(i)|bit(j);
        }
        if(pc(p)+pc(S)!=N-1||pc(p)%2!=1)continue;
        while(p){int i=low(p);p&=p-1;E|=edge[i][z];}
        Vec adj=graph(E);
        for(int i=0;i<N;i++)assert(pc(adj[i])%2);
        if(flood(adj,1,bit(N)-1)==bit(N)-1)trees.push_back(E);
    }
}
// Test Eq. (2) directly on traces of the actual partial forest, without
// enumerating profiles. Merge two traces only if marking a new clique edge.
bool price(const Vec& blocks,int m,U deficit,int x=-1,int y=-1){
    int cost=0;U merged=0;
    if(x>=0){deficit^=bit(x)|bit(y);}
    for(int i=0;i<m;i++){
        U A=blocks[i];
        if(x>=0&&(A&(bit(x)|bit(y)))){
            if((A&bit(x))&&(A&bit(y)))return false;
            merged|=A;continue;
        }
        int nneed=pc(A&deficit);
        cost+=nneed?nneed:2;
    }
    if(x>=0){
        m--;int nneed=pc(merged&deficit);cost+=nneed?nneed:2;
    }
    if(m==1){if(!deficit)m1++;else fail1++;return !deficit;}
    if(pc(deficit)%2||cost>2*(m-1))return false;
    if(cost==2*(m-1))atBudget++;else slack++;
    return true;
}
U completion(U J,const Vec& f) {
    auto h=graph(J);
    U X=outside,ports=0;
    int pin=0,merges=0;
    while(X){
        U K=flood(h,X&-X,outside);X^=K;U colors=0;int p=0;
        for(U t=K;t;t&=t-1){
            int x=low(t);if(pc(h[x])%2)continue;
            ports|=bit(x);p++;
            if(colors&bit(f[x])){repeated++;return 0;}
            colors|=bit(f[x]);
        }
        if(!p){portless++;return 0;}
        if(p>1){pin+=p;merges+=p-1;}
    }
    U E=J;
    for(U t=ports;t;t&=t-1)E|=edge[low(t)][f[low(t)]];
    auto adj=graph(E);Vec blocks={};int m=0; U D=clique;
    while(D){U B=flood(adj,D&-D,bit(N)-1)&clique; blocks[m++]=B;D^=B;}
    if(pc(E)+m!=N){cyclic++;return 0;}
    assert(merges==k-m && pin<=2*(k-1));
    if(pin==2*(k-1))boundEq++;
    U need=0;
    for(int d=n;d<N;d++)if(pc(adj[d])%2==0)need|=bit(d);
    U ans=price(blocks,m,need)?E:0;
    for(int i=n;i<N;i++)for(int j=i+1;j<N;j++){
        if(price(blocks,m,need,i,j)){
            assert(pin<=2*(k-2)&&merges+1<=k-1);
            ans|=edge[i][j];
        }
    }
    return ans;
}
int w(const Vec& W,U mask){
    int res=0;
    while(mask){U A=flood(W,mask&-mask,mask);res+=pc(A)%2;mask^=A;}
    return res;
}
void shortcuts(U H,U bad){
    Vec W={},h=graph(H);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&(h[i]&h[j]))W[i]|=bit(j);
    int odd=w(W,outside);
    bool ok=odd<(k==2?2:k-2);
    assert((bad&rightMask)==(ok?0:rightMask));
    for(int i=0;i<n;i++){
        if(w(W,outside^bit(i))<k-1){
            suffX++;for(int d=n;d<N;d++)assert(!(bad&edge[i][d]));
        }
    }
    bool isolatedEdge=false;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&(H&edge[i][j])){
        if(h[i]==bit(j)&&h[j]==bit(i)){isolatedEdge=true;assert(bad&edge[i][j]);}
        for(U z=h[j]&~bit(i);z;z&=z-1){
            U triple=bit(i)|bit(j)|bit(low(z));
            if(w(W,outside^triple)<k-1){
                suffH++;assert(!(bad&edge[i][j]));
                // W is induced AFTER common neighbours are computed in H.
                U rest=outside^triple;
                for(U p=rest;p;p&=p-1)for(U q=rest&~bit(low(p));q;q&=q-1)
                    if(h[low(p)]&h[low(q)]&triple)twoswitch++;
            }
        }
    }
    if(k>=n+4){large++;assert((bad!=0)==isolatedEdge);}
    if(n>0&&!H&&k==n+2)assert(bad&rightMask);
    if(n==4&&k==2){
        U path=edge[0][1]|edge[1][2]|edge[2][3],diamond=leftMask^edge[2][3];
        if(H==path||H==diamond||H==leftMask){
            int xc=0;for(int i=0;i<n;i++)xc+=bool(bad&edge[i][n]);
            printf("Table %s clique=%d crossing=%d internal=%d w=%d\n",
                   H==path?"P4":H==diamond?"diamond":"K4",pc(bad&rightMask),xc,pc(bad&leftMask),odd);
            assert(odd==0&&!(bad&rightMask));
            assert(H==path?bad==(crossMask|path):H==diamond?bad==edge[0][1]:bad==0);
        }
    }
}
void grid(){
    labels();build();int hc=1<<L;
    vector<U> fail(hc),rare(hc),allow(hc);
    U sections=bit(k)-1;int patterns=1;
    for(int i=0;i<n;i++)patterns*=sections;
    LL localGood=0,localSingle=0;
    for(int a=0;a<patterns;a++){
        int u=a;U cross=0;bool once=true;Vec f={};
        for(int i=0;i<n;i++){
            U q=u%sections+1;u/=sections;f[i]=n+low(q);
            if(pc(q)!=1)once=false;
            for(U c=q;c;c&=c-1)cross|=edge[i][n+low(c)];
        }
        // Group true witness trees by their EXACT restriction J to X.
        fill(allow.begin(),allow.end(),0);
        U unavailable=crossMask^cross;
        for(U T:trees)if(!(T&unavailable))allow[T&leftMask]|=T;
        if(once){
            singles+=hc;localSingle++;
            for(U J=0;J<U(hc);J++){
                U cert=completion(J,f);
                if(allow[J]!=cert){
                    printf("Mismatch N=%d n=%d J=%u attachments=%u direct=%u budget=%u\n",N,n,J,cross,allow[J],cert);abort();
                }
                strict++;
            }
        }
        // Upward union over all J contained in H.
        for(int d=1;d<hc;d*=2)for(int b=0;b<hc;b+=2*d)
            for(int j=b;j<b+d;j++)allow[j+d]|=allow[j];
        for(U H=0;H<U(hc);H++){
            U G=H|cross|rightMask;assert(!(allow[H]&~G));U miss=G^allow[H];
            fail[H]|=miss;if(once)rare[H]|=miss;
            U types[]={H,cross,rightMask};
            for(int i=0;i<3;i++){on[i]+=pc(types[i]&allow[H]);off[i]+=pc(types[i]&miss);}
            if(k==2&&n==4&&once){
                if(H==(leftMask^edge[2][3])&&f==Vec{4,4,5,5})assert(miss==edge[0][1]);
                if(H==(edge[0][1]|edge[1][2]|edge[2][3])&&f==Vec{4,5,5,5})assert(miss&edge[0][4]);
            }
            if(k==4&&n==2&&H&&once)assert(miss&edge[0][1]);
        }
        cases+=hc;
    }
    for(U H=0;H<U(hc);H++){
        assert(fail[H]==rare[H]);  // per mark, including every individual crossing
        U types[]={H,crossMask,rightMask};
        for(int i=0;i<3;i++){no[i]+=pc(types[i]&fail[H]);yes[i]+=pc(types[i]&~fail[H]);}
        if(N%2==0)shortcuts(H,fail[H]);else assert(fail[H]==(H|crossMask|rightMask));
        if(!fail[H]){good++;localGood++;}
        outGraphs++;
    }
    printf("N=%d k=%d X=%d trees=%zu H=%d patterns=%d singleton=%lld passing=%lld\n",N,k,n,trees.size(),hc,patterns,localSingle,localGood);
}
int main(){
    for(N=2;N<=8;N++)for(k=2;k<=N;k++){n=N-k;grid();}
    printf("Pairs=%lld passing=%lld failing=%lld family graphs=%lld singletons=%lld exact-J comparisons=%lld\n",outGraphs,good,outGraphs-good,cases,singles,strict);
    for(int i=0;i<3;i++)printf("%s concrete marks yes=%lld no=%lld universal marks yes=%lld no=%lld\n",i==0?"H":i==1?"crossing":"clique",on[i],off[i],yes[i],no[i]);
    printf("Price tests one block yes=%lld no=%lld saturated yes=%lld slack yes=%lld\n",m1,fail1,atBudget,slack);
    printf("Rejected repeated labels=%lld portless=%lld cyclic=%lld attaining label bound=%lld\n",repeated,portless,cyclic,boundEq);
    printf("Sufficiency: crossing=%lld internal oriented paths=%lld second pairs with centre in triple=%lld large-clique pairs=%lld\n",suffX,suffH,twoswitch,large);
    puts("PASS");
}
