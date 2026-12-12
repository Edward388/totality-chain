/-
  lang/SatakeT — the unramified local comparison of the LGL statement (rung L5).
  At an unramified place v of norm q = N v, a Hecke eigen-system of GL_n is given by the eigenvalues t_i of
  the Hecke operators T_(v,i) (i = 0 … n, t_0 = 1). Its Satake polynomial is
      heckePoly n q t = Σ_(i=0..n) (−1)^i q^(i(i−1)/2) t_i X^i        (lowest degree first)
  and the Galois side contributes the reversed characteristic polynomial of ρ(Frob_v),
      revChar n A = det (I − X A) = X^n charPoly(1/X),
  so the comparison reads PEq (heckePoly n q t) (revChar n A) (normalised so that the eigenvalues of
  ρ(Frob_v) are the Satake parameters times q^((n−1)/2), the arithmetic normalisation).
    tri i            i(i−1)/2
    heckeCoef        the coefficient (−1)^i q^(i(i−1)/2) t_i
    heckePoly        the list of coefficients for i = 0 … n
    revList, revChar reversal of a coefficient list of length n + 1; det (I − X A)
  Lean 4 core only; definitions, no axioms.
-/
import lang.GalRep

namespace SatakeT

open NumField GalRep

/-- i(i−1)/2, by recursion: tri (i + 1) = tri i + i. -/
def tri : Nat → Nat
  | 0 => 0
  | i + 1 => tri i + i

/-- (−1)^i. -/
def sgnI : Nat → Int
  | 0 => 1
  | i + 1 => - sgnI i

/-- the coefficient of X^i: (−1)^i q^(i(i−1)/2) t_i. -/
def heckeCoef (q : Nat) (t : Nat → Int) (i : Nat) : Int := sgnI i * (Int.ofNat q) ^ (tri i) * t i

/-- Σ_(i=0..n) (−1)^i q^(i(i−1)/2) t_i X^i, lowest degree first. -/
def heckePoly (n q : Nat) (t : Nat → Int) : ZP := (List.range (n + 1)).map (heckeCoef q t)

/-- the coefficients of X^n p(1/X) for p of degree ≤ n: entry i is the coefficient n − i of p. -/
def revList (n : Nat) (p : ZP) : ZP := (List.range (n + 1)).map (fun i => cf p (n - i))

/-- det (I − X A) = X^n det (X^(−1) I − A). -/
def revChar (n : Nat) (A : Mat) : ZP := revList n (charPoly n A)

/-- **the unramified comparison at v**: the Hecke polynomial of t equals det (I − X ρ(Frob_v)). -/
def LocalMatch (n q : Nat) (t : Nat → Int) (A : Mat) : Prop := PEq (heckePoly n q t) (revChar n A)

end SatakeT

#print axioms SatakeT.tri
#print axioms SatakeT.sgnI
#print axioms SatakeT.heckeCoef
#print axioms SatakeT.heckePoly
#print axioms SatakeT.revList
#print axioms SatakeT.revChar
#print axioms SatakeT.LocalMatch
