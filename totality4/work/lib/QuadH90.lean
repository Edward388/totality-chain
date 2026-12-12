/-
  lib/QuadH90.lean — T46 shared library: Hilbert 90 in the concrete field F_(p²) = F_p[√n] (lib/QuadField), for
  R = F_p (every element fixed by the Frobenius, nonzero elements invertible, p = 2m + 1 with m > 0) and a
  non-residue n (n^m = −1):
    quad_elems      the p² pairs (i, j), i, j < p, are distinct elements of R[√n]
    quad_h90        N_2(z) = 1 ⇒ ∃ b t, b t = 1 ∧ z = b · t^p          (norms and traces taken in R[√n])
    quad_add_h90    Tr_2(a) = 0 ⇒ ∃ c, c^p − c = a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadNoZD

namespace LibQuadH90
open DetChain LibRing LibQuadRing LibPairList

variable {R : Type} [DecidableEq R] (K : CRing R) (n : R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
include hp hc in
theorem quad_elems (h10 : K.one ≠ K.zero) :
    LibPoly.Dist (pairs (LibCastNChar.fpl K (k + 1)) (LibCastNChar.fpl K (k + 1))) ∧
    (pairs (LibCastNChar.fpl K (k + 1)) (LibCastNChar.fpl K (k + 1))).length = (k + 1) * (k + 1) := by
  have hd := LibCastNChar.dist_fpl K k hc hp h10 (k + 1) (Nat.le_refl _)
  refine ⟨dist_pairs _ hd _ hd, ?_⟩
  rw [len_pairs, LibCastNChar.len_fpl]

omit [DecidableEq R] in
include hp hc in
/-- The common setting: data needed to apply lib/H90Full and lib/AddH90Full to R[√n] with e + 1 = 2. -/
theorem quad_setting (m : Nat) (hm : 0 < m) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (hn : pw K n m = K.neg K.one) :
    (∃ k', k = k' + 1) ∧ (k + 1) ^ 1 < (k + 1) * (k + 1) ∧
    (∀ θ : R × R, pw (quad K n) θ ((k + 1) ^ (1 + 1)) = θ) := by
  match m, hm with
  | m' + 1, _ =>
    refine ⟨⟨2 * m' + 1, by rw [hk]; lib_nat⟩, ?_, fun θ => ?_⟩
    · rw [hk, show (2 * (m' + 1) + 1) ^ 1 = 2 * m' + 3 by lib_nat,
        show (2 * (m' + 1) + 1) * (2 * (m' + 1) + 1) = (2 * m' + 3) + (4 * m' * m' + 10 * m' + 5 + 1) by lib_nat]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    · rw [show (k + 1) ^ (1 + 1) = (k + 1) * (k + 1) by lib_nat, LibEuler.pw_mul_r]
      exact LibQuadFrob.quad_fix2 K n k hp hc (m' + 1) hk hn θ.1 θ.2 (hall _) (hall _)

include hp hc in
/-- **Hilbert 90 in F_p[√n].** -/
theorem quad_h90 (hK : NoZD K) (h10 : K.one ≠ K.zero) (h2 : K.one ≠ K.neg K.one)
    (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one) (m : Nat) (hm : 0 < m) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (hn : pw K n m = K.neg K.one) (z : R × R)
    (hN : LibNormFp.nrmF (quad K n) k z (1 + 1) = (quad K n).one) :
    ∃ b t : R × R, (quad K n).mul b t = (quad K n).one ∧ z = (quad K n).mul b (pw (quad K n) t (k + 1)) :=
  match quad_setting K n k hp hc m hm hk hall hn, quad_elems K k hp hc h10 with
  | ⟨⟨k', hk'⟩, hlt, hfix⟩, ⟨hd, hlen⟩ =>
    LibH90Full.h90_full (quad K n) k hp (LibQuadCharP.char_quad K n k hc)
      (LibQuadNoZD.quad_nozd K n hK h10 h2 hinv k m hm hk hall hn) (LibQuadNoZD.quad_one_ne K n h10)
      (LibQuadField.quad_field K n hK h10 h2 hinv k m hm hk hall hn) k' hk' 1 _ hd (by rw [hlen]; exact hlt)
      (fun θ _ => hfix θ) z hN

include hp hc in
/-- **Additive Hilbert 90 in F_p[√n].** -/
theorem quad_add_h90 (hK : NoZD K) (h10 : K.one ≠ K.zero) (h2 : K.one ≠ K.neg K.one)
    (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one) (m : Nat) (hm : 0 < m) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (hn : pw K n m = K.neg K.one) (a : R × R)
    (ha : LibASFrob.trc (quad K n) k a (1 + 1) = (quad K n).zero) :
    ∃ c : R × R, sub (quad K n) (pw (quad K n) c (k + 1)) c = a :=
  match quad_setting K n k hp hc m hm hk hall hn, quad_elems K k hp hc h10 with
  | ⟨⟨k', hk'⟩, hlt, hfix⟩, ⟨hd, hlen⟩ =>
    LibAddH90Full.add_h90_full (quad K n) k hp (LibQuadCharP.char_quad K n k hc)
      (LibQuadNoZD.quad_nozd K n hK h10 h2 hinv k m hm hk hall hn) (LibQuadNoZD.quad_one_ne K n h10)
      (LibQuadField.quad_field K n hK h10 h2 hinv k m hm hk hall hn) k' hk' 1 _ hd (by rw [hlen]; exact hlt)
      (fun θ _ => hfix θ) a ha

end LibQuadH90

#print axioms LibQuadH90.quad_elems
#print axioms LibQuadH90.quad_setting
#print axioms LibQuadH90.quad_h90
#print axioms LibQuadH90.quad_add_h90
