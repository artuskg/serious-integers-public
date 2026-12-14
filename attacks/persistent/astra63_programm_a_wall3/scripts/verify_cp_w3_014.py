#!/usr/bin/env python3
"""Exact tent integrals and a quadratic wedge at a full B5 specialization."""
import argparse
from fractions import Fraction as F
from subprocess import run


def dist(x):
    return abs(x-round(x))


def profiles(x):
    a, b, c = [dist(j*x) for j in (1, 2, 4)]
    return sorted((2*min(a, b), 2*min(a, c)))


def integral_test():
    # All possible folds and pair intersections lie on this rational grid.
    grid = sorted({F(i, j) for j in range(1, 9) for i in range(j+1)})
    expected = [(F(4, 15), 88), (F(2, 5), 40)]
    for idx, (mean, variation) in enumerate(expected):
        y = [profiles(x)[idx] for x in grid]
        slopes = [(b-a)/(v-u) for a, b, u, v in zip(y, y[1:], grid, grid[1:])]
        total = sum((b+a)*(v-u)/2 for a, b, u, v in zip(y, y[1:], grid, grid[1:]))
        tv = sum(abs(b-a) for a, b in zip(slopes, slopes[1:]+slopes[:1]))
        if total != mean or tv != variation:
            raise ValueError((total, tv))


GP = r"""
b=1727;
xy=[[34265408,5181],[47666928,12089],[67251108,12089],[94959096,12089],[134345058,12089],[190631442,12089]];
ii=Mod(z,z^2+b);
g=prod(j=1,#xy,xy[j][1]+ii*xy[j][2])^14;
u=abs(polcoef(lift(g),1)); r=-polcoef(lift(g),0);
be=Mod(t,t^2-1728*u*t+1728*(r+1)/b-1);
q=vector(6,i,xy[i][1]^2+b*xy[i][2]^2);
x1=-b*(be+prod(i=1,6,q[i]^(2*min(i,7-i)))/49);
a1=3*b; a2=2*b^2*be;
dup(w)=(w^4-2*a1*w*w-8*a2*w+a1^2)/(4*(w^3+a1*w+a2));
dn(w)=lcm(denominator(trace(w)),denominator(norm(w)));
x2=dup(x1);x4=dup(x2);d=dn(x1)*dn(x2)*dn(x4);
v=x1-x2;w=x1-x4;
det0=d*(v*conj(w)-conj(v)*w)/(be-conj(be));
if(det0==0 || poldegree(lift(det0))!=0,error("dependent"));
print("wedge ",vector(6,i,valuation(lift(det0),q[i])));
print("pair ",vector(6,i,valuation(abs(norm(d*v)*norm(d*w)),q[i])));
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    integral_test()
    res = run(["gp", "-fq", "-s", "180M"], input=GP, text=True, capture_output=True,
              check=True, timeout=120)
    if res.stderr:
        raise ValueError(res.stderr[-500:])
    from ast import literal_eval
    wedge, norms = [literal_eval(line.split(" ", 1)[1]) for line in res.stdout.splitlines()]
    low, high = zip(*(profiles(F(i, 7)) for i in range(1, 7)))
    if len(wedge) != 6 or any(v < 7*r for v, r in zip(wedge, low)):
        raise ValueError("missing quadratic wedge divisibility")
    if not any(v == 7*r for v, r in zip(wedge, low)):
        raise ValueError("need a tight local wedge")
    if not any(v < 14*r for v, r in zip(norms, high)):
        raise ValueError("the independent witness must reject the dependent norm estimate")
    print("The two means are 4/15 and 2/5. A true quadratic wedge attains its local floor and rejects the dependent-case charge.")


if __name__ == "__main__":
    main()
