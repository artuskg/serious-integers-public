// Exact moments for the prime-linear part. Columns: 1, sum trace, divided
// difference, Adams. Every row is scaled by (p-h)^j, j=0,...,45.
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
using namespace std;
using Z=mpz_class;
constexpr int M=86000000,D=46;
void ck(bool x){if(!x)throw runtime_error("ledger");}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);int p,c,k=0,lo=2;char ch;ck(bool(cin>>p>>ch>>c));
 while(lo<=M){int hi=min(M,lo+2*(lo/16)),h=(lo+hi)/2;Z W[D][4];
  while(p<=hi){ck(lo<=p&&p!=41959&&ch==','&&abs(c)<=4&&16*abs(p-h)<=h);
   int t=abs(c)<=2?2*c:(c>0?1:-1),v=abs(c)<=2?0:(abs(c)==3?t:-t),a=abs(c)<=2?c:-2*t;
   ck((t+5*v-2*a)%5==0);Z x=1;for(int j=0;j<D;++j){W[j][0]+=x;W[j][1]+=t*x;W[j][2]+=v*x;W[j][3]+=a*x;x*=p-h;if(!sgn(x))break;}
   ++k;int b=p;if(!(cin>>p>>ch>>c)){ck(b==85999937);p=M+1;}ck(p>b);
  }
  cout<<lo<<' '<<hi<<' '<<h;
  for(auto &row:W)for(auto &x:row)cout<<' '<<x;
  cout<<'\n';lo=hi+1;
 }
 ck(k==4998469);
}
