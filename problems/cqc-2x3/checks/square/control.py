"""An exact negative value of the test on a state with positive gap."""
from pathlib import Path
import runpy

env = runpy.run_path(str(Path(__file__).with_name("examples.py")))
Box, g, root, require, check, mixed, sq, logtwo = (
    env[k] for k in ["Box", "g", "root", "require", "check", "mixed", "sq", "logtwo"])
s, e = Box("0.8"), Box("0.05")
rp = root(sq(s)+sq(e)+root(2)*s*e*3/4)
rm = root(sq(s)+sq(e)-root(2)*s*e*3/4)
require(0 < rm.l and rm.u < rp.l and rp.u < 1, "positive on the plane")
z = root(Box(3)/8)
u, v = s*(1-z)/2, s*(1+z)/2
J = mixed(u, v)-mixed(s/2, s/2)
# The spread for a whitened pair equals z at zero flag weight.
require((1+z-root(Box(8)/3)).u < 0, "equal weights")
require((2+5*z-root(Box(107)/3)).u < 0, "reversed weights")
correction = (5+2*z-root(Box(107)/3))/5
require(correction.l > 0, "strongest weights")
gamma = (1-root((1+root(1-sq(s)))/2))/2
bound = (J+(2-root(2))*gamma*correction)/logtwo()
actual = ((g(rp)+g(rm))/2-g(root(2)*s/2)+2*g(s/2)-g(u)-g(v))/logtwo()
check("test with the best weights (bits)", bound, "-.002052", "-.002051")
check("actual gap (bits)", actual, ".18378", ".18379")
