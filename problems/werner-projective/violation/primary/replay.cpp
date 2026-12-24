#include "rows.hpp"
using namespace iris;
int main(int argc, char **argv) {
    ieee();
    int passed = 0;
    for (int i = 1; i < argc; i++) {
        try {
            ifstream f(argv[i]);
            Chart a;
            a.read(f);
            vector<Code> q(2 * a.size);
            for (auto &k : q)
                insist(bool(f >> k), "price input");
            f >> ws;
            insist(f.eof(), "trailing data");
            a.assemble();
            double begin = double(clock()) / CLOCKS_PER_SEC;
            auto u = control(a, q);
            double bound = (I(a.limit) + u.deficit).hi();
            bool ok = bound < a.target.lo();
            cout << argv[i] << " " << (ok ? "pass" : "fail") << " billionths "
                 << Z(ceil(up(bound * 1.e9))) << " energy " << setprecision(12) << a.limit
                 << " least " << setprecision(8) << u.slack << " excess " << u.deficit
                 << " row " << u.worst << " CPU " << begin << ' '
                 << clock() * 1. / CLOCKS_PER_SEC << endl;
            passed += ok;
        } catch (const exception &e) {
            cerr << argv[i] << " reject " << e.what() << endl;
        }
    }
    return argc > 1 && passed == argc - 1 ? 0 : 1;
}
