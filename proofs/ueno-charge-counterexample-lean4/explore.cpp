#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t; using W=uint64_t;
using V=vector<int>;
int get(W w,int i){return w>>(2*i)&3;}
int pal(W w,const V &vs){int m=0;for(int i:vs)m|=1<<get(w,i);return m;}
W canon(W w,int n){
 int a[4]={-1,-1,-1,-1},used=0; W v=0;
 for(int i=0;i<n;i++){int &c=a[get(w,i)]; if(c<0)c=used++;v|=W(c)<<(2*i);} return v;
}
string show(W w,int n){string r;for(int i=0;i<n;i++)r+='0'+get(w,i);return r;}
string vs(const V &f){string r; for(int i:f) r+=i<10?'0'+i:'a'+i-10;return r;}
struct Disk{
 int n=5; U adj[32]={}; V B{0,1,2,3,4}; vector<V> faces; vector<W> ws;
 void edge(int u,int v){adj[u]|=1u<<v;adj[v]|=1u<<u;}
 void face(V f){for(int i=0;i<(int)f.size();i++) edge(f[i],f[(i+1)%f.size()]);faces.push_back(f);}
 Disk(){
  face(B);
  for(W w=0;w<1024;w++){
   if(canon(w,5)!=w||pal(w,B)!=15)continue;
   int i=0;while(i<5&&get(w,i)!=get(w,(i+1)%5))i++;if(i==5)ws.push_back(w);
  } assert(ws.size()==5);
 }
 string desc()const{string s=vs(B);for(auto &f:faces)s+=" "+vs(f);return s;}
 bool add(int i,int m,int k){
  if((int)B.size()<=k||m<=k||B.size()+m-2*k<3||n+m-k-1>31)return false;
  rotate(B.begin(),B.begin()+i,B.end());
  if(m==k+1&&(adj[B[0]]>>B[k]&1))return false;
  V f(B.begin(),B.begin()+k+1); int old=n;
  for(int j=k+1;j<m;j++)f.push_back(n++);
  B.erase(B.begin()+1,B.begin()+k);
  for(int j=old;j<n;j++)B.insert(B.begin()+1,j);
  reverse(f.begin(),f.end());face(f);
  vector<W> next;
  for(W w:ws)for(int a=0;a<(1<<(2*(n-old)));a++){
   W v=w|(W(a)<<(2*old));bool ok=true;
   for(int j=0;j<m;j++)if(get(v,f[j])==get(v,f[(j+1)%m])){ok=false;break;}
   if(ok && (m!=5||pal(v,f)==15))next.push_back(v);
  }
  ws.swap(next);return !ws.empty();
 }
 bool chord()const{for(int i=0;i<(int)B.size();i++)for(int j=i+2;j<(int)B.size();j++)if((i||j+1!=(int)B.size())&&(adj[B[i]]>>B[j]&1))return true;return false;}
 template<class F>void moves(W w,F op)const{
  U a[32],c[4]={};memcpy(a,adj,n*4);
  for(int i=0;i<n;i++)c[get(w,i)]|=1u<<i;
  for(auto &f:faces)if(f.size()==5){
   int i=0;while(get(w,f[i])!=get(w,f[(i+2)%5]))i++;
   int v=f[(i+1)%5];
   for(int j:{3,4}){int u=f[(i+j)%5];a[u]|=1u<<v;a[v]|=1u<<u;}
  }
  for(int x=0;x<4;x++)for(int y=x+1;y<4;y++){
   U left=c[x]|c[y];while(left){
    U q=left&-left,S=q;left^=q;
    while(q){
      int i=__builtin_ctz(q);q&=q-1;
      U add=a[i]&left; q|=add;S|=add;left^=add;
    }
    W v=w;for(U t=S;t;t&=t-1)v^=W(x^y)<<(2*__builtin_ctz(t));
    op(x,y,S,v);
   }
  }
 }
 // Color-name orbits of a projected Kempe class
 vector<array<int,4>> scores(bool verbose=false)const{
  assert(B.size()==5);unordered_set<W> seen;vector<array<int,4>> ret;
  for(W v:ws)if(seen.insert(v).second){
   vector<W> todo{v};int count[4]={};
   for(int ii=0;ii<(int)todo.size();ii++){
     W w=todo[ii];bool full=pal(w,B)==15;int e=0;
     moves(w,[&](int,int,U,W z){if(full&&pal(z,B)!=15)e++; W t=canon(z,n); if(seen.insert(t).second)todo.push_back(t);});
     assert(e%2==0&&e<=4);count[full?e/2:3]++;
     if(verbose)cout<<" "<<show(w,n)<<":"<<(full?e:-1);
   }
   if(verbose)cout<<endl;
   ret.push_back({count[0],count[1],count[2],count[3]});
  }
  if(seen.size()!=ws.size()){cerr<<desc()<<" expected "<<ws.size()<<" vs "<<seen.size()<<endl;for(W w:seen)if(find(ws.begin(),ws.end(),w)==ws.end())cerr<<show(w,n)<<" ";cerr<<endl;abort();}return ret;
 }
 string key()const{
  // canonical cyclic embedding recording each directed dart and the face on its left
  int nxt[32][32]={};
  for(auto &f:faces)for(int j=0;j<(int)f.size();j++)nxt[f[j]][f[(j+1)%f.size()]]=f[(j+2)%f.size()]+1;
  string best;
  for(int j=0;j<(int)B.size();j++){
   V q;int idx[32]={};string s;
   auto put=[&](int x){if(!idx[x]){q.push_back(x);idx[x]=q.size();}s+=char(idx[x]);};
   for(int k=0;k<(int)B.size();k++)put(B[(j+k)%B.size()]);
   s+=char(0);
   vector<pair<int,int>> todo;
   for(int k=0;k<(int)B.size();k++)todo.emplace_back(q[k],q[(k+1)%B.size()]);
   U used[32]={};
   for(int k=0;k<(int)todo.size();k++){
    auto [x,y]=todo[k]; if((used[x]>>y&1)||!nxt[x][y])continue;
    int u=x,v=y;
    do{assert(s.size()<500);used[u]|=1u<<v;put(u);todo.emplace_back(v,u);int t=nxt[u][v]-1;assert(t>=0);u=v;v=t;}while(u!=x||v!=y);s+=char(0);
   }
   if(best.empty()||s<best)best=s;
  }
  return best;
 }
};
int visited=0,tested=0; double best=100;
int bestN=100;
void check(const Disk&d,bool verbose=false){
 tested++;int p=0;for(auto &f:d.faces)p+=f.size()==5;
 for(auto a:d.scores(verbose)){
  auto [z,t,q,r]=a;
  int s=t+4*q-2*z;
  double x=double(s)/(z+t+q+r);
  if(verbose|| (z && r && (x<best || (x==best&&d.n<bestN) || s<0))){
   if(z&&r&&x<=best){best=x;bestN=d.n;}
   cout<<tested<<" P"<<p<<" "<<d.desc()<<" : "<<z<<" "<<t<<" "<<q<<" "<<r<<" slack "<<s<<" ratio "<<x<<endl;
   if(r&&s<0)exit(0);
  }
 }
}
unordered_set<string> seen;
int maxcost=11,maxp=4;
void dfs(const Disk&d,int cost,int p){
 visited++;if(!seen.insert(d.key()).second)return;
 int b=d.B.size();
 if(b==5)check(d);
 if(cost>=maxcost) return;
 for(int m:{3,5})for(int k=m-1;k>=1;k--){
   if(m==5&&p>=maxp)continue;
   int b2=b+m-2*k;if(b2<3||b2>9||cost+1+max(0,abs(b2-5)-2*(maxp-p-(m==5)))>maxcost)continue;
   for(int i=0;i<b;i++){
    Disk e=d;if(!e.add(i,m,k))continue;
    if(b2==3)continue;
    dfs(e,cost+1,p+(m==5));
   }
 }
}
int main(int argc,char**argv){
 if(argc>1)maxcost=atoi(argv[1]);if(argc>2)maxp=atoi(argv[2]);
 Disk d;dfs(d,0,1);
 cerr<<"visited "<<visited<<" unique "<<seen.size()<<" tested "<<tested<<endl;
}
