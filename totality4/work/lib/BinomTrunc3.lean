/-
  lib/BinomTrunc3.lean — T46 shared library (G1538a, for agent3 T45 6f-A′-1): the first four binomial terms are
  a lower bound, and a concave-quadratic transfer lemma.

    tr3 x v M      6x^{N} + 6N x^{N−1}v + 3N(N−1) x^{N−2}v² + N(N−1)(N−2) x^{N−3}v³,   N = M + 3
    tr3_succ       (x + v)·tr3 M = tr3 (M+1) + N(N−1)(N−2)·x^M v⁴                         (Pascal, any ring)
    tr3_le         x, v ≥ 0  ⇒  tr3 x v M ≤ 6 (x + v)^{M+3}                               (ordered ring)
    conc_id        D X (α − βw − γw²) = (X − wD)Dα + w(αD² − βXD − γX²) + γwX(X − wD)      (any ring)
    conc_nonneg    α, γ, w, D, X ≥ 0, wD ≤ X, αD² − βXD − γX² ≥ 0  ⇒  0 ≤ D X (α − βw − γw²)
                   (a concave quadratic that is ≥ 0 at 0 and at X/D is ≥ 0 at every w ∈ [0, X/D]; no division)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebPow

namespace LibBinomTrunc3
open DetChain LibRing YMChain

variable {R : Type} (K : CRing R)

def six : R := K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)
def three : R := K.add (K.add K.one K.one) K.one

def tr3 (x v : R) (M : Nat) : R :=
  K.add (K.add (K.add (K.mul (six K) (pw K x (M + 3)))
    (K.mul (K.mul (six K) (castN K (M + 3))) (K.mul (pw K x (M + 2)) v)))
    (K.mul (K.mul (three K) (K.mul (castN K (M + 3)) (castN K (M + 2)))) (K.mul (pw K x (M + 1)) (K.mul v v))))
    (K.mul (K.mul (castN K (M + 3)) (K.mul (castN K (M + 2)) (castN K (M + 1)))) (K.mul (pw K x M) (K.mul v (K.mul v v))))

theorem tr3_succ (x v : R) (M : Nat) :
    K.mul (K.add x v) (tr3 K x v M)
      = K.add (tr3 K x v (M + 1))
          (K.mul (K.mul (castN K (M + 3)) (K.mul (castN K (M + 2)) (castN K (M + 1))))
            (K.mul (pw K x M) (K.mul (K.mul v v) (K.mul v v)))) := by
  unfold tr3 six three
  try rw [show pw K x (M + 1 + 3) = K.mul (K.mul (K.mul (K.mul (pw K x M) x) x) x) x from rfl]
  try rw [show pw K x (M + 1 + 2) = K.mul (K.mul (K.mul (pw K x M) x) x) x from rfl]
  try rw [show pw K x (M + 1 + 1) = K.mul (K.mul (pw K x M) x) x from rfl]
  try rw [show pw K x (M + 3) = K.mul (K.mul (K.mul (pw K x M) x) x) x from rfl]
  try rw [show pw K x (M + 2) = K.mul (K.mul (pw K x M) x) x from rfl]
  try rw [show pw K x (M + 1) = K.mul (pw K x M) x from rfl]
  try rw [show castN K (M + 1 + 3) = K.add K.one (K.add K.one (K.add K.one (K.add K.one (castN K M)))) from rfl]
  try rw [show castN K (M + 1 + 2) = K.add K.one (K.add K.one (K.add K.one (castN K M))) from rfl]
  try rw [show castN K (M + 1 + 1) = K.add K.one (K.add K.one (castN K M)) from rfl]
  try rw [show castN K (M + 3) = K.add K.one (K.add K.one (K.add K.one (castN K M))) from rfl]
  try rw [show castN K (M + 2) = K.add K.one (K.add K.one (castN K M)) from rfl]
  try rw [show castN K (M + 1) = K.add K.one (castN K M) from rfl]
  lib_ring

/-- D X (α − βw − γw²) = (X − wD)Dα + w(αD² − βXD − γX²) + γwX(X − wD). -/
theorem conc_id (α β γ w D X : R) :
    K.mul (K.mul D X) (sub K (sub K α (K.mul β w)) (K.mul γ (K.mul w w)))
      = K.add (K.add (K.mul (sub K X (K.mul w D)) (K.mul D α))
          (K.mul w (sub K (sub K (K.mul α (K.mul D D)) (K.mul β (K.mul X D))) (K.mul γ (K.mul X X)))))
          (K.mul (K.mul γ (K.mul w X)) (sub K X (K.mul w D))) := by
  unfold sub; lib_ring

section Ord
variable (O : ORing K)

theorem le_of_add_nn (a b c : R) (hc : O.le K.zero c) (h : K.add a c = b) : O.le a b := by
  have h2 := O.add_le_add _ _ _ _ (O.le_refl a) hc
  have e : K.add a K.zero = a := by lib_ring
  rw [e, h] at h2; exact h2

/-- **Truncated binomial.** x, v ≥ 0 ⇒ tr3 x v M ≤ 6 (x + v)^{M+3}. -/
theorem tr3_le (x v : R) (hx : O.le K.zero x) (hv : O.le K.zero v) :
    ∀ M, O.le (tr3 K x v M) (K.mul (six K) (pw K (K.add x v) (M + 3)))
  | 0 => by
    have e : tr3 K x v 0 = K.mul (six K) (pw K (K.add x v) (0 + 3)) := by
      unfold tr3 six three
      show _ = K.mul _ (K.mul (K.mul (K.mul K.one (K.add x v)) (K.add x v)) (K.add x v))
      rw [show pw K x (0 + 3) = K.mul (K.mul (K.mul K.one x) x) x from rfl,
        show pw K x (0 + 2) = K.mul (K.mul K.one x) x from rfl,
        show pw K x (0 + 1) = K.mul K.one x from rfl,
        show pw K x 0 = K.one from rfl,
        show castN K (0 + 3) = K.add K.one (K.add K.one (K.add K.one K.zero)) from rfl,
        show castN K (0 + 2) = K.add K.one (K.add K.one K.zero) from rfl,
        show castN K (0 + 1) = K.add K.one K.zero from rfl]
      lib_ring
    rw [e]; exact O.le_refl _
  | M + 1 => by
    have hxv : O.le K.zero (K.add x v) := by
      have h := O.add_le_add _ _ _ _ hx hv
      have e : K.add K.zero K.zero = K.zero := by lib_ring
      rw [e] at h; exact h
    have ih := tr3_le x v hx hv M
    have h1 := O.mul_le_mul_right _ _ _ ih hxv
    have hex : O.le K.zero (K.mul (K.mul (castN K (M + 3)) (K.mul (castN K (M + 2)) (castN K (M + 1))))
            (K.mul (pw K x M) (K.mul (K.mul v v) (K.mul v v)))) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O _)
          (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O _) (LibLCHeat.castN_nonneg K O _)))
        (O.mul_nonneg _ _ (LibChebPow.pw_nonneg K O x hx M)
          (O.mul_nonneg _ _ (O.mul_nonneg _ _ hv hv) (O.mul_nonneg _ _ hv hv)))
    have h2 := le_of_add_nn K O _ _ _ hex (tr3_succ K x v M).symm
    have e1 : K.mul (tr3 K x v M) (K.add x v) = K.mul (K.add x v) (tr3 K x v M) := K.mul_comm _ _
    have e2 : K.mul (K.mul (six K) (pw K (K.add x v) (M + 3))) (K.add x v)
        = K.mul (six K) (pw K (K.add x v) (M + 1 + 3)) := by
      show _ = K.mul (six K) (K.mul (pw K (K.add x v) (M + 3)) (K.add x v)); lib_ring
    rw [e1, e2] at h1
    exact O.le_trans _ _ _ h2 h1

/-- **Concave transfer.** α, γ, w, D, X ≥ 0, wD ≤ X and αD² − βXD − γX² ≥ 0 ⇒ 0 ≤ DX(α − βw − γw²). -/
theorem conc_nonneg (α β γ w D X : R) (hα : O.le K.zero α) (hγ : O.le K.zero γ) (hw : O.le K.zero w)
    (hD : O.le K.zero D) (hX : O.le K.zero X) (hwD : O.le (K.mul w D) X)
    (hq : O.le K.zero (sub K (sub K (K.mul α (K.mul D D)) (K.mul β (K.mul X D))) (K.mul γ (K.mul X X)))) :
    O.le K.zero (K.mul (K.mul D X) (sub K (sub K α (K.mul β w)) (K.mul γ (K.mul w w)))) := by
  have hs : O.le K.zero (sub K X (K.mul w D)) := by
    have h := O.add_le_add _ _ _ _ hwD (O.le_refl (K.neg (K.mul w D)))
    have e : K.add (K.mul w D) (K.neg (K.mul w D)) = K.zero := by lib_ring
    rw [e] at h; exact h
  rw [conc_id K α β γ w D X]
  have a := O.mul_nonneg _ _ hs (O.mul_nonneg _ _ hD hα)
  have b := O.mul_nonneg _ _ hw hq
  have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ hγ (O.mul_nonneg _ _ hw hX)) hs
  have ab := O.add_le_add _ _ _ _ a b
  have abc := O.add_le_add _ _ _ _ ab c
  have e : K.add (K.add K.zero K.zero) K.zero = K.zero := by lib_ring
  rw [e] at abc; exact abc

end Ord

end LibBinomTrunc3

#print axioms LibBinomTrunc3.tr3_le
#print axioms LibBinomTrunc3.conc_nonneg

#print axioms LibBinomTrunc3.tr3_succ
#print axioms LibBinomTrunc3.conc_id
#print axioms LibBinomTrunc3.le_of_add_nn
