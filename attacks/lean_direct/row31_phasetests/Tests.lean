import row31_phasetests.Dispatch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace Row31.Tests

open Row31.Hermite Row31.Hermite.RatBackend
def tests : List Bool := [
  squarefree (mul [-1,0,1] [-1,0,1]) == [-1,0,1],
  signature [-1,0,1] [1] == 2,
  signature [1,0,1] [1] == 0,
  signature [-1,0,1] [0,1] == 0,
  signature [-1,0,1] [-1,1] == -1,
  inertia 2 [[0,1],[1,0]] == 0,
  inertia 2 [[1,1],[1,1]] == 1,
  realizes [([-2,0,1],1),([0,1],2)],
  !(realizes [([1,0,1],1)]),
  realizes [([1,-2,1],1)],
  realizes [([0,1],2),([-1,1],0)],
  !(realizes [([0,1],0),([-1,1],2)]),
  realizes [([],1),([0,0,-1],0)],
  !(realizes [([],2)]),
  realizes [],
  realizes [([0,0,0,1],0)],
  realizes [([1,0,0],2),([-1,0,0],0)],
  !(realizes [([0,1],1),([0,0,1],2)])]
#eval tests
#guard tests.all id

open Row31.Hermite
def x := Term.var 0
def y := Term.var 1
def squareTerm (t : Term) := times t t
def lit := Term.lit
def cases : List Bool := [
  evalBool (.ex (.zero (plus (squareTerm x) (lit (-2))))),
  !evalBool (.ex (.zero (plus (squareTerm x) (lit 1)))),
  evalBool (.ex (.conj (.pos x) (.pos (plus (lit 1) (minus x))))),
  !evalBool (.ex (.conj (.pos x) (.zero (squareTerm x)))),
  evalBool (.ex (.zero (squareTerm (plus x (lit 2))))),
  evalBool (.neg (.ex (.neg (.ex (.zero (plus x y)))))),
  !evalBool (.ex (.neg (.ex (.pos (plus x y))))),
  evalBool (.ex (.ex (.zero (plus (times x y) (lit 1))))),
  !evalBool (.zero (lit 1)),
  evalBool (.neg (.ex (.pos (minus (squareTerm x)))))]
#eval cases
#guard cases.all id

open Row31.Phase

/-- No global correctness hypothesis is used. The guard or order-one branch
is reached before the proof-dependent search, on every one of these data. -/
def answers : List (Bool × ℕ) := [
  runAt Encode.run (([],[]),0) (by intro h; exact absurd h (by decide)),
  runAt Encode.run (([0],[1]),0) (by intro h; exact absurd h (by decide)),
  runAt Encode.run (([1],[]),0) (by intro h; exact absurd h (by decide)),
  runAt Encode.run (([1],[0]),0) (by intro h; exact absurd h (by decide)),
  runAt Encode.run (([2],[1]),0) (by intro h; exact absurd h (by decide)),
  runAt Encode.run (([-1],[1]),1) (by intro h; exact absurd h (by decide)),
  runAt Encode.run (([-1],[1]),0) (by intro h; exact absurd h (by decide)),
  runAt Encode.run (([1],[1]),24) (by intro h; exact absurd h (by decide))]
#eval answers
#guard answers == [(false,0),(false,0),(false,0),(false,0),
  (false,0),(true,0),(false,0),(false,0)]

/-- Evaluate the actual critical subformula in its integer environment.
The three bases are 1, i and -i. Set A=2, ν=1 and the imaginary
constant coefficients to ±b. Then E=e and the oriented coefficient is 2|b|.
This is an algebra test only, without asserting a sampled presentation. -/
def criticalTest (b e : ℤ) : Bool :=
  let v : ℕ → ℤ
    | 0 | 1 | 2 | 4 | 19 => 1
    | 6 => e
    | 8 => 2
    | 21 => b
    | 22 | 33 | 36 => -1
    | 35 => -b
    | _ => 0
  (Sym.eliminate (Encode.critical 6 [(1,true),(1,true),(1,true)])).eval v

def endpoints := [(0,0),(6,0),(7,0),(-7,0),(0,-1),(8,1)].map
  (fun a => criticalTest a.1 a.2)
#eval endpoints
#guard endpoints == [false,false,true,true,true,false]

end Row31.Tests
