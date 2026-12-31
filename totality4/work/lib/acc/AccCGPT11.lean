/-
  lib/acc/AccCGPT11.lean — T46 shared library (P vs NP cell 5' round 1695, route (u1'), CGPT Theorem 11 in a
  stronger form). Let F be a field in which x^(q−1) = 1 for x ≠ 0 (q = n + 2, e.g. Z_p with p = q) and let
  F_1, …, F_r be polynomials in k variables of degrees ≤ d_1, …, d_r (SysDeg). If the system has a Boolean common
  zero, it has at least 2^(k − (q−1) Σ d_i) Boolean common zeros (cgpt11). This is the bound of Chattopadhyay–Goyal–
  Pudlák–Thérien, Theorem 11 (|K| ≥ 2^n / p^((p−1)D)), with 2 in place of p in the denominator; the proof is
  AccCWCount.sysP (the indicator Π (1 − F_i^(q−1)), degree ≤ (q−1) Σ d_i) plus AccCubePoly.af_poly
  (Alon–Füredi on {0,1}^k), with no averaging.
    bcnt, bcnt_eq, cgpt11
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCWCount
import lib.acc.AccCubePoly

namespace LibAccCGPT11
open DetChain LibRing LibSum LibLegSum LibAccCWDeg LibAccCWMul LibAccCWCount LibAccCubeAF LibAccCubePoly

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- number of Boolean common zeros of the system. -/
def bcnt (k : Nat) (Fs : List (List (R × List Nat))) : Nat :=
  cnt K k (fun xs => indK (toSemi K) (allZ K (xs.map (bR K)) Fs))

variable (n : Nat) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one)

include hfer in
theorem bcnt_eq (k : Nat) (Fs : List (List (R × List Nat))) (ds : List Nat) (hS : SysDeg k Fs ds) :
    cnt K k (gP K (sysP K k n Fs)) = bcnt K k Fs :=
  cnt_congr K k _ _ (eqOn_all k _ _ (fun xs => sysP_eval K n hfer k (xs.map (bR K)) Fs ds hS))

include hfer in
/-- **CGPT Theorem 11 (Boolean solutions of a low-degree system), Alon–Füredi form.** -/
theorem cgpt11 (k : Nat) (Fs : List (List (R × List Nat))) (ds : List Nat) (hS : SysDeg k Fs ds)
    (hex : 0 < bcnt K k Fs) : 2 ^ (k - dsum ds * (n + 1)) ≤ bcnt K k Fs := by
  rw [← bcnt_eq K n hfer k Fs ds hS] at hex ⊢
  exact af_poly K k _ _ (sysP_deg K k n Fs ds hS) hex

end LibAccCGPT11

#print axioms LibAccCGPT11.bcnt_eq
#print axioms LibAccCGPT11.cgpt11
