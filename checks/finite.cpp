// Exhaustive finite checks of the extremal graph inequalities. No path-query code.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using Row=array<int,5>;
int pop(int m){return __builtin_popcount((unsigned)m);}
int main(){
 long long total=0,totalOrders=0,strict=0;
 for(int n=1;n<=5;n++){
   int all=(1<<n)-1;
   vector<Row> orders;
   Row p={0,1,2,3,4};
   do{
     Row before={};
     int seen=0;
     for(int i=0;i<n;i++){before[p[i]]=seen;seen|=1<<p[i];}
     orders.push_back(before);
   }while(next_permutation(p.begin(),p.begin()+n));
   int valid=0,equality=0,atCap=0;
   for(int mask=0;mask<(1<<(n*(n-1)));mask++){
     int M=pop(mask);
     if(M>2*n)continue;
     int at=0;
     Row out={},in={};
     for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
       if(mask>>at&1){out[i]|=1<<j;in[j]|=1<<i;}
       at++;
     }
     int O=0,I=0,F=0,tri=0;
     for(int i=0;i<n;i++){
       if(pop(out[i])!=2)O|=1<<i;
       if(pop(in[i])!=2)I|=1<<i;
       int b=out[i]|1<<i;
       if(pop(b)==3){
         bool full=true;
         for(int j=0;j<n;j++)if(b>>j&1)
           full&=out[j]==(b^(1<<j)) && in[j]==out[j];
         if(full)tri|=b;
       }
     }
     for(int i=0;i<n;i++)if(!(O>>i&1) && (out[i]&~in[i]&~O))F|=1<<i;
     assert(!(O&F));
     int exc=I|O|F;
     assert(!(exc&tri));
     int residual=all&~(exc|tri);
     for(int i=0;i<n;i++)if(residual>>i&1)
        assert((out[i]&residual)==(in[i]&residual) && pop(out[i]&residual)<=2);
     // Literal subset check. A subset is acyclic iff every nonempty
     // subset of it has a sink. Only orders up to five are tested.
     int alpha=0;
     for(int a=1;a<=all;a++)if(pop(a)>alpha){
        bool ok=true;
        for(int b=a;b;b=(b-1)&a){
           bool sink=false;
           for(int i=0;i<n;i++)if((b>>i&1) && !(out[i]&b)){sink=true;break;}
           if(!sink){ok=false;break;}
        }
        if(ok)alpha=pop(a);
     }
     int d=3*alpha-n;
     assert(d>=0 && 3*d>=2*n-M);
     assert(4*pop(O)+3*pop(F)<=48*d && pop(I)<=12*d);
     assert(pop(exc)<=28*d && 5*alpha>=5*(pop(tri)/3)+2*pop(residual));
     assert(n-pop(tri)<=173*d);
     if(M<2*n){assert(d>0);strict++;if(d<=3)atCap++;}
     if(!d){assert(M==2*n && tri==all);equality++;}
     long long bonus=0,baseline=0;
     for(const Row& prior:orders){
       int S=0,T=0;
       for(int i=0;i<n;i++)if(!(out[i]&prior[i]))S|=1<<i;
       for(int i=0;i<n;i++)if(F>>i&1){
         int early=out[i]&prior[i];
         if(pop(early)==1 && !(early&S))T|=1<<i;
       }
       assert(!(S&T) && 2*pop(S)+pop(T)<=2*alpha);
       bonus+=pop(T);baseline+=pop(S);
     }
     long long expected=0;
     for(int i=0;i<n;i++)expected+=orders.size()/(1+pop(out[i]));
     assert(baseline==expected && 24*bonus>=(long long)orders.size()*pop(F));
     valid++;
   }
   cout<<"N="<<n<<" digraphs="<<valid<<" order checks="<<valid*orders.size()
       <<" strict at largest k="<<atCap<<" zero slack="<<equality<<"\n";
   total+=valid;totalOrders+=valid*orders.size();
 }
 cout<<"PASS graphs="<<total<<" strict="<<strict<<" orders="<<totalOrders<<"\n";
}
