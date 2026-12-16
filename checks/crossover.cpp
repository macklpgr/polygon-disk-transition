// C++17. Estimate P(a) from the marked Poisson process, using a common
// cloud across parameters. No discretisation of rotation or translation.
// Build with c++ -std=c++17 -O3 -ffp-contract=off crossover.cpp -o crossover
// ./crossover 100000 1729      or      python3 verify.py ./crossover
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
constexpr double inf = numeric_limits<double>::infinity();
constexpr double tau = 6.28318530717958647693;
constexpr array<double,9> parameters = {0, .1, .3, 1, 3, 10, 30, 100, inf};
struct Vec {
    double x,y;
    Vec operator+(Vec r) const {return {x+r.x,y+r.y};}
    Vec operator-(Vec r) const {return {x-r.x,y-r.y};}
    Vec operator*(double a) const {return {x*a,y*a};}
    double dot(Vec r) const {return x*r.x+y*r.y;}
    double cross(Vec r) const {return x*r.y-y*r.x;}
    double norm() const {return hypot(x,y);}
};
struct Point {Vec u; double x,z;};
struct Plane {Vec u; double b,m;};  // H <= u.v + b + m w
struct Basis {int r[3];};
struct State {Vec v; double h;};
struct Result {
    double s=-inf, boundary=inf, w=0;
    Vec v={0,0};
    double residual=0, competitor=-inf;
    bool bounded=false, uncertain=false;
    int pieces=0;
    double fit() const {return exp(-2*max(0.,boundary-s));}
};
struct NumericalIssue {};
struct NeedMorePoints {};

// A basis is dual feasible when its three unit vectors surround zero.
// The objective at a fixed w is then bounded by the barycentric mean of
// the three intercepts. Equality is obtained if the three active planes
// intersect at a point satisfying all other constraints.
bool surrounds(Vec a, Vec b, Vec c) {
    double x=a.cross(b), y=b.cross(c), z=c.cross(a);
    return (x>0 && y>0 && z>0) || (x<0 && y<0 && z<0);
}
Basis initial(const vector<Point>& cloud) {
    int n=static_cast<int>(cloud.size());
    for (int j=1;j<n;j++) for (int k=j+1;k<n;k++)
        if (surrounds(cloud[0].u,cloud[j].u,cloud[k].u))
            return {{0,j,k}};
    throw NeedMorePoints{};
}
void pivot(const vector<Plane>& rows, Basis& B, int enter) {
    for(int i=0;i<3;i++)
        if(surrounds(rows[enter].u,rows[B.r[(i+1)%3]].u,rows[B.r[(i+2)%3]].u)){
            B.r[i]=enter;
            return;
        }
    throw NumericalIssue{};
}
struct Triple {
    const Plane &a,&b,&c;
    Vec e,f;
    double det;
    Triple(const vector<Plane>& p,const Basis& B): a(p[B.r[0]]), b(p[B.r[1]]),
        c(p[B.r[2]]), e(b.u-a.u), f(c.u-a.u), det(e.cross(f)) {
        if(abs(det)<1.e-12) throw NumericalIssue{};
    }
    State solve(double x,double y,double z) const {
        Vec v={((x-y)*f.y-(x-z)*e.y)/det, ((x-z)*e.x-(x-y)*f.x)/det};
        return {v,x+a.u.dot(v)};
    }
    State at(double w) const {return solve(a.b+a.m*w,b.b+b.m*w,c.b+c.m*w);}
    State slope() const {return solve(a.m,b.m,c.m);}
};

Result solve(const vector<Point>& cloud, double a) {
    Result best;
    Basis B=initial(cloud);
    const bool finite=a>0 && isfinite(a);
    const int branches=finite ? 3 : 1;
    vector<Plane> rows;
    rows.reserve(branches*cloud.size());
    for(auto p:cloud) for(int j=0;j<branches;j++){
        int k=finite ? j-1 : 0;
        double b=p.z+(finite ? a*k*(k-2*p.x) : 0.);
        rows.push_back({p.u,b,2*(k-p.x)});
    }
    // For finite a, w=a*t, H=S-w^2/a. For a=infinity use w directly.
    // First solve the dual LP at the left endpoint (at zero for infinity).
    double w=finite ? -.5*a : 0;
    for(int& i:B.r) i=branches*i+(finite ? 1 : 0);
    int n=static_cast<int>(rows.size());
    int it=0;
    for(;;) {
        if(++it>20*n+100) throw NumericalIssue{};
        auto q=Triple(rows,B).at(w);
        double least=-1.e-12*(1+abs(q.h)+abs(w));
        int entering=-1;
        for(int i=0;i<n;i++){
            if(i==B.r[0] || i==B.r[1] || i==B.r[2]) continue;
            auto& r=rows[i];
            double slack=r.u.dot(q.v)+r.b+r.m*w-q.h;
            if(slack<least){least=slack; entering=i;}
        }
        if(entering<0) break;
        pivot(rows,B,entering);
    }
    auto visit=[&](State q) {
        double lift=finite ? w*w/a : 0;
        double s=q.h+lift;
        if(!isfinite(s)) throw NumericalIssue{};
        // The endpoints represent the same rotation. Do not count the
        // right endpoint again as a second candidate.
        if(finite && w==a*.5) return;
        if(s>best.s) {
            best.competitor=best.s;
            best.s=s; best.v=q.v; best.w=w;
            best.boundary=q.v.norm()+abs(w)-lift;
        } else best.competitor=max(best.competitor,s);
    };

    // Within one basis H is affine and S is convex. Hence the global
    // maximum occurs at a breakpoint or at the identified endpoints.
    // With no quadratic lift H is concave, so for the infinite case
    // follow its initial uphill direction until the slope changes sign.
    double direction=1;
    bool first=true;
    for(;;) {
        if(++best.pieces>20*n+100) throw NumericalIssue{};
        Triple triple(rows,B);
        State q=triple.at(w), g=triple.slope();
        if(isinf(a)) {
            if(first) direction=g.h>0 ? 1 : -1;
            if(abs(g.h)<1.e-12) throw NumericalIssue{};
            if(direction*g.h<0){visit(q);break;}
        } else visit(q);
        first=false;
        if(a==0 || (finite && w==.5*a)) break;
        int entering=-1;
        double step=finite ? .5*a-w : inf;
        for(int i=0;i<n;i++){
            if(i==B.r[0] || i==B.r[1] || i==B.r[2]) continue;
            auto& r=rows[i];
            double slack=r.u.dot(q.v)+r.b+r.m*w-q.h;
            if(slack < -1.e-9*(1+abs(w)+abs(q.h))) throw NumericalIssue{};
            double rate=direction*(g.h-r.u.dot(g.v)-r.m);
            if(rate<=0) continue;
            double next=max(0.,slack)/rate;
            if(next<step){step=next;entering=i;}
        }
        if(entering<0) {
            if(!finite) throw NeedMorePoints{};
            w=.5*a;
            // Check that the profile closes at the identified endpoints.
            auto qend=triple.at(w);
            double lift=.25*a;
            double actual=inf;
            for(const auto& p:cloud) {
                double z=.5-abs(p.x);
                actual=min(actual,p.z+p.u.dot(qend.v)+a*(z*z-p.x*p.x));
            }
            if(abs(actual-(qend.h+lift))>1.e-8*(1+abs(actual)))
                throw NumericalIssue{};
            break;
        }
        w+=direction*step;
        pivot(rows,B,entering);
    }
    // Re-evaluate the winning point with the original wrapped objective.
    double actual=inf;
    for(const auto& p:cloud) {
        double r=0;
        if(finite) {
            double y=remainder(p.x-best.w/a,1.);
            r=a*(y*y-p.x*p.x);
        } else if(isinf(a)) r=-2*best.w*p.x;
        actual=min(actual,p.z+p.u.dot(best.v)+r);
    }
    best.residual=abs(actual-best.s);
    if(!isfinite(actual) || best.residual>1.e-8*(1+abs(best.s))) throw NumericalIssue{};
    best.bounded=true;
    best.uncertain=(best.s-best.competitor<=1.e-10*(1+abs(best.s)));
    return best;
}

struct Rng {
    mt19937_64 gen;
    explicit Rng(uint64_t seed):gen(seed){}
    // Strictly between zero and one. Fixed transformation of the RNG.
    double open(){return ((gen()>>12)+.5)*0x1p-52;}
    double depth(){return -.5*log(open());}
};
struct Stats {
    long long n=0, yes=0, flagged=0, points=0, maxpoints=0, failed=0;
    double radii=0, slacks=0;
    double sum=0, squares=0, dsum=0, dsquares=0, maxres=0;
    void add(double p,double previous,bool hit,bool uncertain,int size,double residual) {
        ++n; yes+=hit; flagged+=uncertain;
        points+=size; maxpoints=max(maxpoints,(long long)size);
        sum+=p; squares+=p*p;
        double delta=p-previous;
        dsum+=delta; dsquares+=delta*delta;
        maxres=max(maxres,residual);
    }
    double se(double x,double sq) const {
        return sqrt(max(0.,sq-x*x/n)/(n*(n-1.)));
    }
};
void sample(long long reps,uint64_t seed) {
    Rng rng(seed);
    array<Stats,parameters.size()> stats{};
    // Solve with the first depth subtracted. Its independent Exp(2)
    // distribution gives the conditional probability exp(-2(B-S)_+).
    for(long long r=0;r<reps;r++) {
        vector<Point> cloud;
        double first=rng.depth(), z=0, previous=0;
        auto extend=[&](int target){
            while((int)cloud.size()<target){
                if(!cloud.empty()) z+=rng.depth();
                double theta=tau*rng.open();
                cloud.push_back({{cos(theta),sin(theta)},rng.open()-.5,z});
            }
        };
        extend(12);
        for(size_t i=0;i<parameters.size();i++) {
            Result ans;
            for(;;) {
                try {
                    ans=solve(cloud,parameters[i]);
                    // A later point can only lower the objective. Here
                    // every later point is strictly slack at the winner.
                    double threshold=ans.s+ans.v.norm()+abs(ans.w);
                    if(cloud.back().z>threshold+1.e-9*(1+abs(threshold))) break;
                } catch(NeedMorePoints&) {
                } catch(NumericalIssue&) {
                    ans=Result{}; ans.uncertain=true; break;
                }
                if(cloud.size()>=3072){ans=Result{}; ans.uncertain=true; break;}
                extend(2*static_cast<int>(cloud.size()));
            }
            double p=ans.bounded ? ans.fit() : 0.;
            if(i==0) previous=p;
            if(!ans.bounded) stats[i].failed++;
            if(ans.bounded && ans.s+first>=ans.boundary) {
                stats[i].radii+=ans.v.norm();
                stats[i].slacks+=ans.s+first-ans.boundary;
            }
            stats[i].add(p,previous,ans.bounded && ans.s+first>=ans.boundary,
                         ans.uncertain,(int)cloud.size(),ans.residual);
            previous=p;
        }
    }
    cout << "# samples " << reps << " seed " << seed << "\n";
    cout << "# a mean se lo95sim hi95sim raw delta se_delta uncertain avg_N max_N max_residual failed fit_radius fit_slack\n";
    double radius=sqrt(log(2*parameters.size()/.05)/(2*reps));
    for(size_t i=0;i<parameters.size();i++) {
        const auto& r=stats[i];
        double f=double(r.flagged)/r.n;
        cout<<setprecision(10)<<parameters[i]<<" "<<r.sum/r.n<<" "
            <<r.se(r.sum,r.squares)<<" "<<max(0.,r.sum/r.n-radius-f)<<" "
            <<min(1.,r.sum/r.n+radius+f)<<" "<<double(r.yes)/r.n<<" "
            <<r.dsum/r.n<<" "<<r.se(r.dsum,r.dsquares)<<" "<<r.flagged<<" "
            <<double(r.points)/r.n<<" "<<r.maxpoints<<" "<<r.maxres<<" "
            <<r.failed<<" "<<(r.yes ? r.radii/r.yes : -1)<<" "
            <<(r.yes ? r.slacks/r.yes : -1)<<"\n";
    }
}
void stream() {
    // Finite clouds supplied by the independent verification script.
    // A negative parameter stands for infinity. No depth truncation.
    int n; double a;
    while(cin>>n>>a){
        vector<Point> cloud(n);
        for(auto& p:cloud) cin>>p.u.x>>p.u.y>>p.x>>p.z;
        try{
            auto r=solve(cloud,a<0 ? inf : a);
            cout<<setprecision(17)<<"OK "<<r.s<<" "<<r.v.x<<" "<<r.v.y<<" "
                <<r.w<<" "<<r.boundary<<" "<<r.residual<<" "<<r.pieces<<"\n";
        } catch(NeedMorePoints&){cout<<"UNBOUNDED\n";}
          catch(NumericalIssue&){cout<<"UNCERTAIN\n";}
    }
}
int main(int argc,char** argv) {
    if(argc==2 && string(argv[1])=="--clouds"){stream();return 0;}
    if(argc>3){cerr<<"usage: crossover [samples [seed]]\n";return 1;}
    long long count=argc>1 ? stoll(argv[1]) : 100000;
    if(count<2) throw invalid_argument("at least two samples required");
    sample(count,argc>2 ? stoull(argv[2]) : 1729);
}
