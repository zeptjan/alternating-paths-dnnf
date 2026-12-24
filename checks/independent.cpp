// Graphs encoded in base four on unordered pairs. No path-query search.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
int bits[64];
int main(){
 for(int i=1;i<64;i++)bits[i]=bits[i/2]+i%2;
 long long sparse=0,strict=0,pairs=0,total=0,nonempty=0,conflicts=0,allEq=0;
 for(int n=1;n<=5;n++){
  long long eq=0,ct=0;int all=(1<<n)-1;
  for(int code=0;code<1<<(n*(n-1));++code){
   int a[5]={},b[5]={},c=code;
   for(int i=0;i<n;i++)for(int j=0;j<i;j++,c/=4){
    if(c&1){a[i]|=1<<j;b[j]|=1<<i;}
    if(c&2){a[j]|=1<<i;b[i]|=1<<j;}
   }
   ++total;
   int M=0,tri=0,O=0,I=0,F=0,y[5]={},z[5]={},w[5]={},irreg=0;
   bool tight=true;
   for(int i=0;i<n;i++){
    M+=bits[a[i]];
    O+=bits[a[i]]!=2; I+=bits[b[i]]!=2;
    irreg+=bits[a[i]]!=2||b[i]!=a[i];
    if(bits[a[i]]==2) for(int j=0;j<n;j++)if((a[i]>>j&1)&&!(a[j]>>i&1)&&bits[a[j]]==2){
      F|=1<<i;y[i]=j;
      for(int l=0;l<n;l++)if(l!=j&&(a[i]>>l&1))z[i]=l;
      for(int l=0;l<n;l++)if(l!=z[i]&&(a[j]>>l&1))w[i]=l;
      assert(bits[(1<<i)|(1<<j)|(1<<z[i])|(1<<w[i])]==4);break;
    }
   }
   int left=all;
   while(left){
    int comp=left&-left;
    for(int r=0;r<n;r++)for(int i=0;i<n;i++)if(comp>>i&1)comp|=a[i]|b[i];
    int m=0;for(int i=0;i<n;i++)if(comp>>i&1)m+=bits[a[i]];
    if(bits[comp]==3&&m==6)tri++;
    else if(bits[comp]!=2||m!=2)tight=false;
    left-=comp;
   }
   // Source recurrence on all subsets, independent of supplied sink enumeration.
   bool dag[32]={true};int alpha=0;
   for(int s=1;s<=all;s++)for(int i=0;i<n;i++)if((s>>i&1)&&!(s&b[i])&&dag[s^(1<<i)]){
     dag[s]=true;alpha=max(alpha,bits[s]);break;
   }
   int D=3*alpha-n,L=2*n-M;
   assert(14*D>=n-3*tri+6*L);
   assert((14*D==n-3*tri+6*L)==tight); // paired triangles require n>=6
   eq+=tight;
   assert(irreg+3*L<=8*D);
   if(L<0)continue;
   ct++;sparse++;strict+=L>0;
   assert(D>=0&&(D!=0||3*tri==n));
   assert(4*O+3*bits[F]+16*L<=48*D&&I+4*L<=12*D);
   int perm[5]={0,1,2,3,4},count=0,hit[5]={},sel[5]={},ts[5]={};
   do{
    ++pairs;++count;
    int prior[5],pos[5],S=0,T=0,seen=0,p[2]={};
    for(int r=0;r<n;r++){
     int i=perm[r];prior[i]=seen;pos[i]=r;
     if(!(a[i]&seen)){S|=1<<i;sel[i]++;}
     seen|=1<<i;
    }
    for(int r=0;r<n;r++){
     int i=perm[r];if(!(F>>i&1))continue;
     int e=prior[i]&a[i];
     bool event=pos[w[i]]<pos[y[i]]&&pos[y[i]]<r&&r<pos[z[i]];
     hit[i]+=event;
     bool take=bits[e]==1&&!(e&S);assert(!event||take);
     if(take){
      ts[i]++;conflicts+=!!(e&T); T|=1<<i;
      p[(e&p[0])!=0]|=1<<i;
     }
    }
    nonempty+=!!T;
    for(int part:p){
      int u=S|part;assert(dag[u]);
      for(int i=0;i<n;i++)if(u>>i&1)assert(!(u&prior[i]&a[i]));
    }
    assert(2*bits[S]+bits[T]<=2*alpha);
   }while(next_permutation(perm,perm+n));
   for(int i=0;i<n;i++){
    assert(sel[i]*(bits[a[i]]+1)==count);
    if(F>>i&1)assert(hit[i]*24==count&&ts[i]>=hit[i]);
   }
  }
  cout<<"n="<<n<<" capped="<<ct<<" sharp-equality (all densities)="<<eq<<"\n";allEq+=eq;
 }
 cout<<"all="<<total<<" equalities="<<allEq<<" capped="<<sparse<<" strict="<<strict<<" orders="<<pairs<<" T nonempty="<<nonempty<<" backward T edges="<<conflicts<<"\n";
 assert(sparse==620532&&strict==435280&&pairs==74091441);
}
