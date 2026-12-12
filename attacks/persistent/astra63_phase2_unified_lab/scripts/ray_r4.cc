// Exact integer centres. Bounds and alternative polynomial checks in verify_r4.py.
// g++ -O3 -std=c++17 ray_r4.cc -lgmpxx -lgmp -o ray ; input: ordered p,code
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <stdexcept>
using namespace std;
using Z=mpz_class;
constexpr unsigned bits=192, B=16384, M=86000000, N=20;
const Z unit=Z(1)<<bits;
const unsigned cuts[]={8388608,16777216,33554432,67108864,M};
const unsigned ys[]={6,7,7,8,8,8,8,9,9};
const unsigned hs[]={16,18,21,25,28,32,36,22,25};
void ck(bool b){if(!b)throw runtime_error("invariant");}
// floor each scaled odd power for the small ratio atanh expansion
Z atanh2(unsigned long a,unsigned long b,unsigned n){
  Z x=(a*unit)/b,y=(x*x)>>bits,s=0;
  for(unsigned j=0;j<n;++j){s+=2*x/(2*j+1);x=(x*y)>>bits;}
  return s;
}
Z grid[B],l2;
Z logm(unsigned m){
  unsigned e=31-__builtin_clz(m);unsigned long u=(unsigned long)m*B,j=u>>e,t=j<<e;
  return e*l2+grid[j-B]+atanh2(u-t,u+t,7);
}
struct Bin{
 long count=0;Z x=0,y=0,d=0;
 void put(long a,long b,const Z &w){++count;if(a||b){x+=a*w;y+=b*w;d+=(a*a+b*b)*(w*w);}}
 void merge(const Bin &v){count+=v.count;x+=v.x;y+=v.y;d+=v.d;}
};
Bin hist[9][7][257],fast[9][7][256]; // 256 if in base but not higher rough cutoff
void emit(unsigned m){
 for(unsigned n=12;n<=N;++n)for(int f=-2;f<16;++f)for(int j=0;j<7;++j){
  Bin b;if(f>=8){for(unsigned k=0;k<256;++k)if(!(k&(1u<<(f-8))))b.merge(fast[n-12][j][k]);}else for(unsigned k=0;k<=256;++k)if(f==-2||(k<256&&(f==-1||!(k&(1u<<f)))))b.merge(hist[n-12][j][k]);
  cout<<m<<' '<<n<<' '<<f<<' '<<j<<' '<<b.count<<' '<<b.x<<' '<<b.y<<' '<<b.d<<'\n';
 }
 cout.flush();
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);ck(sizeof(long)>=8);
 vector<uint16_t> sp(M+1,0);vector<int8_t> val(M+1,0);
 for(unsigned i=2;i*i<=M;++i)if(!sp[i])for(unsigned j=i*i;j<=M;j+=i)if(!sp[j])sp[j]=i;
 int p,c,ct=0;char ch;
 for(unsigned i=2;i<=M;++i)if(!sp[i]&&i!=41959){
   ck(bool(cin>>p>>ch>>c));ck(p==int(i)&&ch==','&&abs(c)<=4);val[i]=c;++ct;
 }
 ck(!(cin>>ch)&&ct==4998469);
 for(unsigned j=0;j<B;++j)grid[j]=atanh2(j,2*B+j,66);
 l2=atanh2(1,3,66);unsigned cut=0;
 for(unsigned m=2;m<=M;++m){
  unsigned p0=sp[m]?sp[m]:m;
  if(p0>2){
   int a=2,b=0;unsigned pp=0,pm=0,om=0,h=m;bool good=true;
   while(h>1){unsigned p=sp[h]?sp[h]:h;h/=p;if(h%p==0){good=false;break;}
    ++om;int t=val[p],u=(abs(t)<=2?2*t:t>0?1:-1),v=(abs(t)<=2?0:abs(t)==3?u:-u);
    if(t==1&&!pp)pp=p;
    if(t==-1&&!pm)pm=p;
    int x=a*u+5*b*v,y=a*v+b*u;ck(!(x%2||y%2));a=x/2;b=y/2;
   }
   if(good){
    ck(om<=7&&abs(a)<=256&&abs(b)<=256);
    unsigned j=om-1;unsigned small=0,z0=0;for(auto v:{pp,pm})for(unsigned h0:{2,4,3,9}){if(v&&v<=2*h0)small|=1u<<z0;++z0;}
    Z x=0,w=0,r=0,t=0;
    if(a||b){x=60*logm(m);w=unit/((unsigned long)m*m);}
    for(unsigned n=1;n<=N;++n){
     if(a||b){
      t=((x*w)>>bits)-30*(n-1)*w;
      if(n>=2)t-=9*(n-2)*r;
      t/=25*n;r.swap(w);w.swap(t);
     }
     if(n<12)continue; fast[n-12][j][small].put(a,b,w); if(p0<=ys[n-12])continue;
     unsigned H=hs[n-12],mask=256;
     if(p0>H){
      mask=0;unsigned z=0;
      for(auto v:{pp,pm})for(unsigned h0:{2,4,3,9}){if(v&&v<=h0*H)mask|=1u<<z;++z;}
     }
     hist[n-12][j][mask].put(a,b,w);
    }
   }
  }
  if(m==cuts[cut]){emit(m);++cut;}
 }
}
