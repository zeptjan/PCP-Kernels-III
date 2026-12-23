// g++ -O3 -std=c++17 sweep.cpp -o verify && ./verify
// Each CSV row has its own deletion bit. A is ordinary (single label),
// B is dynamic. B=1 G=2 R=4. A turn fails only for singleton B then singleton G.
#include <array>
#include <cassert>
#include <iostream>
#include <fstream>
#include <string>
#include <algorithm>
#include <vector>
using namespace std;
constexpr int N=13, V=(1<<N)-1;
using Rows=array<int,N>;
struct Edge {int v; int blue=0,green=0,red=0;};
vector<Edge> out[N];
void visit(int x,int old,int seen,int mask,int& row){
 for(auto &e:out[x]){
  int b=1<<e.v;
  if(seen&b) continue;
  int opts=(!!(mask&e.blue)) + 2*!!(mask&e.green)+4*!!(mask&e.red);
  if(!opts || (old==1 && opts==2))continue;
  row|=b; visit(e.v,opts,seen|b,mask,row);
 }
}
bool valid(const Rows&r,int k){
 for(int x=0;x<N;x++)if(bool(r[x]&k)==bool(k&(1<<x)))return false;
 return true;
}
// Pick an as-yet uncovered vertex. It must be selected or reach a selected
// neighbour. Branch on those choices and prohibit all conflicts.
int solve(const Rows&r,const Rows&clash,int free,int todo,int k){
 if(!todo)return k;
 int best=V, count=N+1;
 for(int t=todo;t;t&=t-1){
  int v=__builtin_ctz(t), choices=free&(r[v]|(1<<v));
  int c=__builtin_popcount(choices);
  if(c<count){best=choices;count=c;if(c<=1)break;}
 }
 for(;best;best&=best-1){
  int v=__builtin_ctz(best), b=1<<v;
  int s=solve(r,clash,free&~(clash[v]|r[v]),todo&~clash[v],k|b);
  if(s>=0)return s;
 }
 return -1;
}
Rows audit(string name,int m) {
 for(auto& v:out)v.clear();
 ifstream f(name+".csv"); string head;getline(f,head);
 int x,y,n=0;char p,q,c;
 while(f>>x>>p>>y>>q>>c){
  assert(0<=x&&x<N&&0<=y&&y<N&&x!=y&&p==','&&q==','&&n<m);
  auto& v=out[x];auto it=find_if(v.begin(),v.end(),[&](Edge e){return e.v==y;});
  if(it==v.end()){v.push_back({y});it=v.end()-1;}
  else assert(name=="B");
  assert(c=='B'||c=='G'||(name=="A"&&c=='R'));
  int& z=c=='B'?it->blue:c=='G'?it->green:it->red;
  assert(z==0);z=1<<n++;
 }
 assert(n==m);
 int total=1<<m,fail=0,win=0;
 Rows r{};
 for(int mask=0;mask<total;mask++){
  r.fill(0); Rows clash{};
  for(int i=0;i<N;i++){
   visit(i,0,1<<i,mask,r[i]);
   for(int t=r[i]|(1<<i);t;t&=t-1)clash[__builtin_ctz(t)]|=1<<i;
  }
  int k=solve(r,clash,V,V,0);
  if(k<0){
   for(int s=0;s<=V;s++)assert(!valid(r,s));
   if(++fail<10) cout<<name<<" kernel-free mask "<<mask<<endl;
  }else{assert(valid(r,k));win++;}
 }
 int pairs=0,I=0,A=0,K=0;
 for(int i:r)pairs+=__builtin_popcount(i);
 for(int s=0;s<=V;s++){
  bool ind=true,abs=true;
  for(int i=0;i<N;i++)if(s&(1<<i))ind &= !(s&r[i]);else abs &= !!(s&r[i]);
  I+=ind; A+=abs; K+=ind&&abs;
 }
 cout<<name<<" total "<<total<<" found and checked "<<win<<" kernel-free "<<fail<<endl;
 cout<<"Full graph: pairs "<<pairs<<" independent "<<I<<" absorbent "<<A<<" kernels "<<K<<endl;
 return r;
}
int main(){
 auto a=audit("A",21);auto b=audit("B",24);
 assert(a==b);cout<<"Identical full reachability relations"<<endl;
}
