/-
  lib/acc/AccTBCirc.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 210 (depth-2 reading of
  walls W34a/W34b): a circuit AND ∘ MOD_m ∘ AND_d with k gates in the middle that computes AND_n (it accepts a set F
  of false inputs exactly when F is empty) needs n < 2dk + 1 + 2^(2dk+1)·kd for m = 6 (and_mod6_circ) and
  n < need (kd) (k(p−1)d + 1) 0 for m = 2p, p an odd prime (and_mod2p_circ). So the top fan-in is at least
  of order log n / d. Both are the negated forms of lib/acc/AccTBFail.degd_tb_exp and lib/acc/AccTB2p.degd_tb2p.
    and_mod6_circ, and_mod2p_circ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTB2p

namespace LibAccTBCirc
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccTBStack LibAccTBFail LibAccTB2p LibAccDeg2Ramsey
open LibAccCWSys LibAccCubeProj LibAccCubeDeg LibAccTBMulti LibAccRamseyD

/-- **AND ∘ MOD_6 ∘ AND_d computing AND_n: n < 2dk + 1 + 2^(2dk+1)·kd.** -/
theorem and_mod6_circ (k d n : Nat) (a : Nat → List Nat → Nat)
    (H : ∀ F, F ∈ pw (up 0 n) → ((∀ j, j < k → md 6 (gv0 (a j) F d) = 0) ↔ F = [])) :
    n < k * (d + d) + 1 + 2 ^ (k * (d + d) + 1) * (k * d) :=
  match Nat.lt_or_ge n (k * (d + d) + 1 + 2 ^ (k * (d + d) + 1) * (k * d)) with
  | Or.inl h => h
  | Or.inr hge =>
    have h0 : ∀ j, j < k → md 6 (gv0 (a j) [] d) = 0 := (H [] (subl_pw (up 0 n) [] (sn _))).2 rfl
    match degd_tb_exp k d n a h0 hge with
    | ⟨F, hF, hne, hacc⟩ => absurd ((H F hF).1 hacc) hne

/-- **AND ∘ MOD_{2p} ∘ AND_d computing AND_n: n < need (kd) (k(p−1)d + 1) 0.** -/
theorem and_mod2p_circ (s k d n : Nat) (hs : 1 ≤ s + s) (hp : LibZp.Prime1 (s + s)) (a : Nat → List Nat → Nat)
    (H : ∀ F, F ∈ pw (up 0 n) → ((∀ j, j < k → md (2 * (s + s + 1)) (gv0 (a j) F d) = 0) ↔ F = [])) :
    n < need (k * d) (k * ((s + s) * d) + 1) 0 :=
  match Nat.lt_or_ge n (need (k * d) (k * ((s + s) * d) + 1) 0) with
  | Or.inl h => h
  | Or.inr hge =>
    have h0 : ∀ j, j < k → md (2 * (s + s + 1)) (gv0 (a j) [] d) = 0 := (H [] (subl_pw (up 0 n) [] (sn _))).2 rfl
    match degd_tb2p s k d n hs hp a h0 hge with
    | ⟨F, hF, hne, hacc⟩ => absurd ((H F hF).1 hacc) hne

end LibAccTBCirc

#print axioms LibAccTBCirc.and_mod6_circ
#print axioms LibAccTBCirc.and_mod2p_circ
