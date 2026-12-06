#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <iomanip>
#include <string>
#include <vector>

struct Gate { int n, out; std::vector<int> idx, cnt; std::vector<double> p; };
struct Node { std::array<int, 16> f{}; int len = 0; int last = -1; double w = 1.0; };
struct Net { int g=0, nw=0, np=0; std::vector<Gate> gates; std::vector<std::vector<int>> bundles; std::vector<int> flag; };

static Net read_net(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open serialized netlist");
    Net net; int nf=0; in >> net.g >> net.nw >> net.np >> nf;
    net.gates.resize(net.g);
    for (int i=0;i<net.g;i++) {
        Gate &x=net.gates[i]; int ni, nt; in >> x.n >> x.out >> ni >> nt;
        x.idx.resize(ni); x.cnt.resize(ni); for(int j=0;j<ni;j++) in >> x.idx[j] >> x.cnt[j];
        x.p.resize(x.n+1); for(int j=0;j<=x.n;j++) in >> x.p[j];
    }
    net.bundles.resize(16);
    for (auto &b: net.bundles) { int n; in >> n; b.resize(n); for(int &x:b) in >> x; }
    net.flag.resize(nf); for(int &x:net.flag) in >> x;
    return net;
}

static inline void propagate(const Net& net, int a, int b, const Node& node,
                             std::vector<uint8_t>& v, std::vector<double>& p) {
    std::fill(v.begin(), v.end(), 0);
    v[1]=1;
    for (int i=0;i<8;i++) { v[2+i]=(a>>i)&1; v[10+i]=(b>>i)&1; v[18+i]=1-v[2+i]; v[26+i]=1-v[10+i]; }
    int fi=0;
    for (int g=0;g<net.g;g++) {
        const Gate& x=net.gates[g]; int ones=0;
        for (size_t j=0;j<x.idx.size();j++) ones += x.cnt[j] * v[x.idx[j]];
        int d=2*ones-x.n; int out=d>0;
        p[g]=x.p[std::abs(d)];
        if (fi<node.len && node.f[fi]==g) { out^=1; fi++; }
        v[x.out]=(uint8_t)out;
    }
}

static inline bool raised(const Net& net, const std::vector<uint8_t>& v) {
    if (net.flag.empty()) return false;
    if (net.flag.size()==1) return v[net.flag[0]] != 0;
    return !(v[net.flag[0]]==0 && v[net.flag[1]]==1);
}
static inline int decode(const Net& net, const std::vector<uint8_t>& v) {
    int z=0;
    for (int i=0;i<16;i++) { int s=0; for(int w:net.bundles[i]) s += v[w]; if (2*s>(int)net.bundles[i].size()) z |= 1<<i; }
    return z;
}

static std::vector<uint8_t> cone(const Net& net, bool product) {
    std::vector<uint8_t> wire(net.nw), mark(net.g);
    if (product) for (const auto& b: net.bundles) for (int w: b) wire[w]=1;
    else for (int w: net.flag) wire[w]=1;
    for (int g=net.g-1; g>=0; g--) {
        if (!wire[net.gates[g].out]) continue;
        mark[g]=1;
        for (int w: net.gates[g].idx) wire[w]=1;
    }
    return mark;
}

struct Result {
    double silent=-1, flag=-1, silent_lb=-1, flag_lb=-1, sres=0, fres=0;
    int sa=0,sb=0,fa=0,fb=0,sla=0,slb=0,fla=0,flb=0;
    uint64_t nodes=0, inputs=0;
};
static void one(const Net& net, const std::vector<uint8_t>& pcone,
                const std::vector<uint8_t>& fcone, const std::vector<double>& psuf,
                const std::vector<double>& fsuf, int a, int b, double delta,
                uint64_t max_nodes, Result& best) {
    std::vector<Node> todo; todo.reserve(65536); todo.push_back(Node{});
    std::vector<uint8_t> v(net.nw); std::vector<double> p(net.g);
    double silent_lb=0, flag_lb=0, silent_residual=0, flag_residual=0; uint64_t nodes=0;
    while(!todo.empty()) {
        Node cur=todo.back(); todo.pop_back(); nodes++;
        propagate(net,a,b,cur,v,p);
        double nofail=1.0;
        for(int g=cur.last+1;g<net.g;g++) nofail*=1.0-p[g];
        double leaf=cur.w*nofail;
        bool bad=(decode(net,v) != a*b), rz=raised(net,v);
        if (bad && !rz) silent_lb += leaf;
        if (rz) flag_lb += leaf;
        double pref=1.0;
        bool cap = nodes + todo.size() >= max_nodes;
        for(int g=cur.last+1;g<net.g;g++) {
            double child=cur.w*pref*p[g];
            double silent_factor = !bad ? (pcone[g] ? 1.0 : std::min(1.0, psuf[g+1]))
                                        : (rz ? (fcone[g] ? 1.0 : std::min(1.0, fsuf[g+1])) : 1.0);
            double flag_factor = rz ? 1.0 : (fcone[g] ? 1.0 : std::min(1.0, fsuf[g+1]));
            Node nxt=cur;
            bool expand = !cap && nxt.len < (int)nxt.f.size() &&
                          (nxt.len < 2 || child * silent_factor >= delta || child * flag_factor >= delta);
            if (child * silent_factor < delta || cap || nxt.len >= (int)nxt.f.size()) {
                silent_residual += child * silent_factor;
            }
            if (child * flag_factor < delta || cap || nxt.len >= (int)nxt.f.size()) {
                flag_residual += child * flag_factor;
            }
            if (expand) { nxt.f[nxt.len++]=g; nxt.last=g; nxt.w=child; todo.push_back(nxt); }
            pref*=1.0-p[g];
        }
    }
    double su=silent_lb+silent_residual, fu=flag_lb+flag_residual;
    if (su>best.silent) { best.silent=su; best.sres=silent_residual; best.sa=a; best.sb=b; }
    if (fu>best.flag) { best.flag=fu; best.fres=flag_residual; best.fa=a; best.fb=b; }
    if (silent_lb>best.silent_lb) { best.silent_lb=silent_lb; best.sla=a; best.slb=b; }
    if (flag_lb>best.flag_lb) { best.flag_lb=flag_lb; best.fla=a; best.flb=b; }
    best.nodes += nodes;
}

int main(int argc,char**argv) {
    if(argc<2){std::cerr<<"usage: tree NET [delta] [max_nodes] [a0] [a1] [b0] [b1]\n";return 2;}
    try {
        Net net=read_net(argv[1]); double delta=argc>2?std::stod(argv[2]):3e-10; uint64_t cap=argc>3?std::stoull(argv[3]):3000000;
        auto pcone=cone(net,true), fcone=cone(net,false); std::vector<double> psuf(net.g+1), fsuf(net.g+1);
        for (int g=net.g-1; g>=0; g--) { psuf[g]=psuf[g+1]+(pcone[g]?net.gates[g].p[1]:0.0); fsuf[g]=fsuf[g+1]+(fcone[g]?net.gates[g].p[1]:0.0); }
        int a0=argc>4?std::stoi(argv[4]):0, a1=argc>5?std::stoi(argv[5]):255;
        int b0=argc>6?std::stoi(argv[6]):0, b1=argc>7?std::stoi(argv[7]):255;
        Result best; for(int a=a0;a<=a1;a++) { for(int b=b0;b<=b1;b++) { one(net,pcone,fcone,psuf,fsuf,a,b,delta,cap,best); best.inputs++; } }
        std::cout << std::setprecision(17) << "{\"silent_ub\":" << best.silent << ",\"flag_ub\":" << best.flag
                  << ",\"a\":" << best.sa << ",\"b\":" << best.sb
                  << ",\"flag_a\":" << best.fa << ",\"flag_b\":" << best.fb
                  << ",\"silent_lb\":" << best.silent_lb << ",\"silent_lb_a\":" << best.sla
                  << ",\"silent_lb_b\":" << best.slb << ",\"flag_lb\":" << best.flag_lb
                  << ",\"flag_lb_a\":" << best.fla << ",\"flag_lb_b\":" << best.flb
                  << ",\"resid\":" << best.sres << ",\"flag_resid\":" << best.fres
                  << ",\"nodes\":" << best.nodes << ",\"inputs\":" << best.inputs << "}\n";
    } catch(const std::exception& e){ std::cerr<<e.what()<<"\n"; return 1; }
}
