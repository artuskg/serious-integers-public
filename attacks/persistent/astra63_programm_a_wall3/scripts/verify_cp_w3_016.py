#!/usr/bin/env python3
"""Quadrature in the cubic coordinate for the degenerating archimedean norms."""
import argparse
from math import gamma, pi, sqrt
import numpy as np
from numpy.polynomial.legendre import leggauss


def norms(L, angles=768):
    t, weights = leggauss(60)
    eps = np.exp(-L)
    zeta = np.exp(1j*pi/3)
    theta = np.exp(1j*pi/6)
    turns = np.exp((2j*pi/angles)*(np.arange(angles)+0.371))
    # Break at the limiting roots and the image of x=0; log radius resolves both.
    cuts = [-22, -6, -1, -.15, -.02, 0, .02, .15, 1, L/2,
            L-1, L-.15, L-.02, L, L+.02, L+.15, L+1, L+6, L+22]
    vals = np.zeros(5)
    for a, b in zip(cuts, cuts[1:]):
        radius = np.exp(.5*(a+b+(b-a)*t))[:, None]
        u = radius*turns
        z = zeta+eps*u
        x = np.sqrt(z)
        den = np.abs(u**3-1j*(1-1j*sqrt(3)*eps*u-eps**2*u*u))
        area = (weights*.5*(b-a))[:, None]*radius**2*(2*pi/angles)
        mass = area/(4*np.abs(z)*den)
        # eps M2(1), eps M2(x), eps M1(phi+), M1(x^2-zeta), mixed norm
        plus, minus = (1+x/theta)/2, (1-x/theta)/2
        vals[0] += (2*mass).sum()
        vals[1] += (2*mass*np.abs(x)**2).sum()
        vals[2] += (mass*(np.abs(plus)+np.abs(minus))).sum()
        vals[3] += (2*mass*radius).sum()
        cross = (1-1j)*u/L
        vals[4] += (mass*(np.abs(plus+1j*minus+cross)+np.abs(minus+1j*plus+cross))).sum()
    return vals


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    c = pi*gamma(1/3)*gamma(1/6)/(12*gamma(2/3)*gamma(5/6))
    short, long = norms(9), norms(55)
    if not np.allclose(long[:3], [2*c, 2*c, c], rtol=.005):
        raise ValueError(("cluster area", long))
    slope = (long[3]-short[3])/46
    if abs(slope-pi) > .015:
        raise ValueError(("annular slope", slope))
    target = 2*c+sqrt(2)*pi
    if not abs(long[4]-target) < min(.13*target, abs(short[4]-target)):
        raise ValueError(("mixed direction", short, long))
    # Model a mistaken single sheet, which would survive a test of log slopes alone.
    if np.isclose(long[1]/2, 2*c, rtol=.005):
        raise ValueError("single-sheet normalization undetected")
    print(f"Rescaled cluster area {long[2]:.6f} (limit {c:.6f}), annular slope {slope:.6f}, mixed-direction convergence.")


if __name__ == "__main__":
    main()
