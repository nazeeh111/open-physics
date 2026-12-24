#include "checkrow.hpp"
using namespace audit;
int main(int argc, char **argv) {
    int accepted = 0;
    for (int i = 1; i < argc; i++) {
        try {
            ifstream f(argv[i]);
            auto h = check(f);
            bool ok = Wide(h.first) * 1000000 < Wide(691999) * ONE;
            accepted += ok;
            cout << argv[i] << ' ' << (ok ? "accept" : "fail") << " billionths "
                 << fit(-floorby(-Wide(h.first) * 1000000000LL, ONE)) << " upper " << h.first
                 << "/" << ONE << ' ';
            cout.precision(14);
            cout << double(h.first) / ONE << " least " << h.second << " CPU "
                 << double(clock()) / CLOCKS_PER_SEC << endl;
        } catch (const exception &e) {
            cerr << "reject " << argv[i] << ' ' << e.what() << endl;
        }
    }
    return argc > 1 && accepted == argc - 1 ? 0 : 1;
}
