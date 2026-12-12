// Actual prime samples. For each color and each safe prime count both log fibers.
#include <vector>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using u=uint64_t;
int legendre(u a,u q){
    u v=1;
    for(u k=(q-1)/2;k;k>>=1,a=a*a%q) if(k&1)v=v*a%q;
    if(v!=1 && v!=q-1)std::abort();
    return v==1?0:1;
}
int main(){
    for(int i=30;i<=31;i++){
    const u Y=1ULL<<i;
    const u qs[][2]={{2147481563,2147481143},{4294963787,4294965887}};
    const u *q=qs[i-30];
    std::vector<bool> c(Y/2);
    for(u p=3;p*p<=Y;p+=2) if(!c[p/2])
        for(u j=p*p;j<=Y;j+=2*p)c[j/2]=true;
    u cells[2][2][2]={},all=0;
    for(u r=i==30?1300469:2079233;r<Y/2;r+=2) if(!c[r/2]){
        for(u p=2*r+1;p<Y;p+=2*r) if(!c[p/2] && 1000*p>=Y && p!=41959){
            all++;
            for(int h=0;h<2;h++)cells[h][(r>>1)&1][legendre(p,q[h])]++;
        }
    }
    for(int h=0;h<2;h++) for(int j=0;j<2;j++)
        std::printf("%llu %d %llu %llu %llu\n",(unsigned long long)q[h],j,
            (unsigned long long)cells[h][j][0],(unsigned long long)cells[h][j][1],(unsigned long long)all);
    }
}
