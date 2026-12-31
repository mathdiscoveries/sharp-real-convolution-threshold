"""Standalone exact checks for the bounds in Section 10 and finite identities."""
from fractions import Fraction as Q
from math import factorial, comb


h = [1, 0, -5, 0, 10, 0, -10, 0, 5, 0, -1]
sites = [0, 4, 8]
energy = sum(x*x for x in h)
mass = sum(abs(h[j]) for j in sites)
assert mass**2 > energy


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


def atan_sum(q, n):
    return sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(n+1))


def pi_bounds():
    lo, hi = Q("3.141592653589"), Q("3.141592653590")
    check(lo < 16*atan_sum(5, 11)-4*atan_sum(239, 12), "pi lower")
    check(16*atan_sum(5, 12)-4*atan_sum(239, 11) < hi, "pi upper")
    return lo, hi


def ternary_certificate(lo, hi):
    a, b = Q("0.98993908284"), Q("0.98993908285")

    def series(x, n, average=False):
        return sum((-x*x)**j / (factorial(j)*((2*j+1) if average else 1))
                   for j in range(n+1))

    check(2*series(a, 15) > series(a, 16, True), "maximizer lower")
    check(2*series(b, 16) < series(b, 15, True), "maximizer upper")
    lower = lo / (32*b*b*series(a, 16, True)**4)
    upper = hi / (32*a*a*series(b, 15, True)**4)
    check(Q("0.5617340")**2 < lower < upper < Q("0.5617341")**2,
          "ternary threshold")
    print("0.5617340 < tau < 0.5617341")


def real_certificate(pi_upper):
    a = Q(8671, 10000)
    root = Q("0.8408964152")
    check(2*root**4 < 1, "fourth root")
    c = Q(1)
    total = Q(1, 3)
    for j in range(1, 31):
        c *= Q(4*j-3, 8*j)
        total += c/(4*j+3)
    base = 4*root*total
    moment = Q(1)
    w = Q(1, 2)
    factor = Q(1)
    for j in range(1, 151):
        moment *= Q(4*j-2, 4*j+1)
        factor -= w*a**j*moment
        w *= Q(2*j-1, 2*j+2)
    factor -= a**151/(1-a)
    lower = Q("0.9396471")
    check(base*factor > lower, "integral lower")
    check(pi_upper*(1-a/2) < Q("0.503874")*4*lower**2, "real threshold")
    check(Q("0.5617340") > Q("1.1148") * Q("0.503874"), "ratio")
    print("I > 0.9396471, gamma < 0.503874, tau/gamma > 1.1148")


def finite_checks():
    # Exercise the real phase identity including signs and one-tap factors.
    count = 0
    for a in range(-3, 4):
        for b in range(-3, 4):
            if a == b == 0:
                continue
            t, e = Q(2*a*b, a*a+b*b), Q(b*b-a*a, a*a+b*b)
            check(t*t+e*e == 1, "tap parameter")
            for k in range(-5, 6):
                x = Q(k, 6)
                g = (b*b + a*b*x)/(a*a + b*b + 2*a*b*x)
                check(2*g == 1+e/(1+t*x), "phase derivative")
                check((1+t*x)**2-e*e*(1-x*x) == (x+t)**2, "phase bound")
                for l in range(-4, 5):
                    x0 = Q(l, 5)
                    f0 = (1+e/(1+t*x0))/2
                    slope = -e*t/(2*(1+t*x0)**2)
                    remainder = e*(t*(x-x0)/(1+t*x0))**2/(2*(1+t*x))
                    check(g-f0-slope*(x-x0) == remainder, "phase residual")
                    count += 1


    # Fixed filters only. Compare a specified support to the separated optimum.
    def example(p, r, d, start, k):
        weights = [abs(sum((-1)**i * comb(r, i)*comb(p, j-i)
                           for i in range(max(0, j-p), min(r, j)+1)))
                   for j in range(p+r+1)]
        best = [0]*(len(weights)+1)
        for _ in range(k):
            nxt = [0]
            for n, value in enumerate(weights, 1):
                nxt.append(max(nxt[-1], value+best[max(0, n-d)]))
            best = nxt
        check(best[-1] == sum(weights[start+d*i] for i in range(k)),
              "fixed-product optimum")
        return Q(best[-1]**2, sum(w*w for w in weights))

    check(example(5, 5, 4, 2, 2) == Q(15**2, 252), "gap four, two sites")
    check(example(5, 5, 4, 0, 3) == Q(16**2, 252), "gap four, three sites")
    q7, q8 = (example(154, 6, 8, 56, k) for k in (7, 8))
    check(Q("0.999491") < q7 < Q("0.999492"), "gap eight, seven sites")
    check(Q("1.000326") < q8 < Q("1.000327"), "gap eight, eight sites")
    print("Fixed-product checks at gaps four and eight passed")
    print("Selected mass", mass, "squared norm", energy, "phase checks", count)
    return count


def save_results(count):
    """Optionally record the values for typesetting after every check."""
    try:
        from ouropen_emit import Emitter
    except ModuleNotFoundError as error:
        if error.name != "ouropen_emit":
            raise
        return
    output = Emitter()
    output.emit("selected_mass", mass, note="Absolute sum on the three selected sites")
    output.emit("row_energy", energy, note="Sum of squared coefficients")
    output.check("support_win", mass**2 > energy)
    output.emit("phase_checks", count, note="Exact tap and angle triples tested")
    output.save()


if __name__ == "__main__":
    pi_lo, pi_hi = pi_bounds()
    ternary_certificate(pi_lo, pi_hi)
    real_certificate(pi_hi)
    count = finite_checks()
    save_results(count)

