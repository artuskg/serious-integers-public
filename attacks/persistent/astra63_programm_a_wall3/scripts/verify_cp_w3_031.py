#!/usr/bin/env python3
"""Direct Appell theta determinants in a nonprincipal elliptic system."""
from argparse import ArgumentParser
from mpmath import mp


def log_determinant(points, degree):
    mat = mp.matrix(degree)
    for row, (x, y) in enumerate(points):
        for j in range(degree):
            entry = mp.fsum(mp.exp(-mp.pi*k*k/degree + 2*mp.pi*mp.j*k*(x+mp.j*y))
                            for k in range(j-3*degree, j+3*degree+1, degree))
            mat[row, j] = entry * mp.exp(-mp.pi*degree*y*y)
    return mp.log(abs(mp.det(mat)))


def main():
    mp.dps = 65
    degree = 36
    line = [(mp.mpf(i)/degree, mp.mpf(1)/18) for i in range(degree)]
    grid = [(mp.mpf(i % 6)/6, mp.mpf(i // 6)/6+mp.mpf(1)/(3*degree))
            for i in range(degree)]
    flat = log_determinant(line, degree)
    spread = log_determinant(grid, degree)
    if not (-274.616 < flat < -274.615 and 22.787 < spread < 22.788):
        raise ValueError(("wrong theta section, row metric or determinant", flat, spread))
    print("The degree-nine polarization at fourth power detects a compressed "
          "determinant in the dual-character strip. The shifted grid is full.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
