/-
  lib/acc/AccD2All.lean — T46 shared library, P vs NP cell 5' (round 920, toward W65deg). **A degree-2 MOD_6 gate
  with a nonzero pair coefficient has at most five inputs of weight in {1, 2, 4, 5}.** d2_all: if the gate has degree
  <= 2 and inputs i, j and four more p1..p4, all distinct with weights in {1, 2, 4, 5}, then pc h a i j = 0; the third
  input k of AccD2Gate.d2_gate is chosen automatically (an even-weight p if there is one, otherwise all four are odd).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccD2Gate
namespace LibAccD2All
set_option autoImplicit false
open LibAccBlockRule (wt)
open LibAccD2Fin (ev)
open LibAccD2Gate (Deg2 pc d2_gate)

/-- **d2_all.** -/
theorem d2_all (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (hD : Deg2 h a n) (i j p1 p2 p3 p4 : Nat)
    (hi : i < n) (hj : j < n) (h1 : p1 < n) (h2 : p2 < n) (h3 : p3 < n) (h4 : p4 < n) (nij : j ≠ i)
    (q1i : p1 ≠ i) (q1j : p1 ≠ j) (q2i : p2 ≠ i) (q2j : p2 ≠ j) (q3i : p3 ≠ i) (q3j : p3 ≠ j) (q4i : p4 ≠ i)
    (q4j : p4 ≠ j) (r12 : p2 ≠ p1) (r13 : p3 ≠ p1) (r14 : p4 ≠ p1) (r23 : p3 ≠ p2) (r24 : p4 ≠ p2) (r34 : p4 ≠ p3)
    (ka kb k1 k2 k3 k4 : Nat) (ca : ka < 4) (cb : kb < 4) (c1 : k1 < 4) (c2 : k2 < 4) (c3 : k3 < 4) (c4 : k4 < 4)
    (wi : a i = wt ka) (wj : a j = wt kb) (w1 : a p1 = wt k1) (w2 : a p2 = wt k2) (w3 : a p3 = wt k3)
    (w4 : a p4 = wt k4) : pc h a i j = false :=
  match e1 : ev (wt k1) with
  | true => d2_gate h a n hD i j p1 p2 p3 p4 hi hj h1 h2 h3 h4 nij q1i q1j r23 r24 r34 (Ne.symm q2i) (Ne.symm q3i)
      (Ne.symm q4i) (Ne.symm q2j) (Ne.symm q3j) (Ne.symm q4j) (Ne.symm r12) (Ne.symm r13) (Ne.symm r14)
      ka kb k1 k2 k3 k4 ca cb c1 c2 c3 c4 wi wj w1 w2 w3 w4 (Or.inl e1)
  | false =>
    match e2 : ev (wt k2) with
    | false => d2_gate h a n hD i j p1 p2 p3 p4 hi hj h1 h2 h3 h4 nij q1i q1j r23 r24 r34 (Ne.symm q2i)
        (Ne.symm q3i) (Ne.symm q4i) (Ne.symm q2j) (Ne.symm q3j) (Ne.symm q4j) (Ne.symm r12) (Ne.symm r13)
        (Ne.symm r14) ka kb k1 k2 k3 k4 ca cb c1 c2 c3 c4 wi wj w1 w2 w3 w4 (Or.inr (Or.inl e2))
    | true => d2_gate h a n hD i j p2 p1 p3 p4 hi hj h2 h1 h3 h4 nij q2i q2j r13 r14 r34 (Ne.symm q1i)
        (Ne.symm q3i) (Ne.symm q4i) (Ne.symm q1j) (Ne.symm q3j) (Ne.symm q4j) r12 (Ne.symm r23) (Ne.symm r24)
        ka kb k2 k1 k3 k4 ca cb c2 c1 c3 c4 wi wj w2 w1 w3 w4 (Or.inl e2)

end LibAccD2All

#print axioms LibAccD2All.d2_all
