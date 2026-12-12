// Complete short positive lifts for x^16+16 at all primes up to 100 million.
#include <cstdint>
#include <cstdio>
#include <vector>
#include <cstdlib>
using u=uint64_t;
u mul(u a,u b,u m){return (__uint128_t)a*b%m;}
u power(u a,u k,u m){
    u r=1;
    for(;k;k>>=1,a=mul(a,a,m))if(k&1)r=mul(r,a,m);
    return r;
}
void require(bool b){if(!b) std::abort();}
int main(){
    constexpr u X=100000000;
    std::vector<bool> composite(X+1);
    for(u i=2;i*i<=X;i++)if(!composite[i])
        for(u j=i*i;j<=X;j+=i)composite[j]=true;
    u count=0,split=0,hits=0;
    for(u p=17;p<=X;p+=16){
        if(composite[p])continue;
        count++;
        const u y=p-16;
        if(power(y,(p-1)/16,p)!=1) continue;
        split++;
        u m=(p-1)&(1-p), k=(p-1)/m;
        u g=2;
        while(power(g,(p-1)/2,p)!=p-1)++g;
        g=power(g,k,p);
        u h=0;
        while((h*k+1)%16)++h;
        u a=power(y,(h*k+1)/16,p);
        for(u i=0; power(a,16,p)!=y; ++i){
            require(i<m/16);
            a=a*g%p;
        }
        u b=power(g,m/16,p),start=a;
        require(power(b,8,p)==p-1);
        for(int j=0;j<16;j++){
            require(a>0 && a<p && (j==0||a!=start));
            u r=power(a,16,p*p)+16;
            require(r%p==0);
            if(r==p*p){
                std::printf("%llu %llu\n",(unsigned long long)p,(unsigned long long)a);
                hits++;
            }
            a=a*b%p;
        }
        require(a==start);
    }
    std::printf("0 %llu %llu %llu\n",(unsigned long long)count,(unsigned long long)split,(unsigned long long)hits);
}
