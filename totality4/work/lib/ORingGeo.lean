/-
  lib/ORingGeo.lean — T46 shared library: geometric sums and geometric domination in an ordered commutative ring
  (YMChain.ORing), for tail bounds.
    sN            sN f n = f 0 + … + f (n−1)
    geo_tele      (1 − r) Σ_(k<n) r^k = 1 − r^n
    pow_nn, pow_le_one   0 ≤ r ≤ 1  ⇒  0 ≤ r^n ≤ 1
    geo_bound     0 ≤ r ≤ 1  ⇒  0 ≤ (1 − r) Σ_(k<n) r^k ≤ 1
    bnd_sN        pointwise Bnd (c_k) (x_k)  ⇒  Bnd (Σ c_k) (Σ x_k)
    geo_dom       c ≥ 0, 0 ≤ r ≤ 1, Bnd (c r^k) (x_k) for all k  ⇒  Bnd c ((1 − r) Σ_(k<n) x_k)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ORingBnd

namespace LibORingGeo
open DetChain YMChain LibORingBnd

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def sN (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sN f n) (f n)

theorem geo_tele (r : R) : ∀ n : Nat,
    K.mul (K.add K.one (K.neg r)) (sN K (fun k => LibRing.pw K r k) n) = K.add K.one (K.neg (LibRing.pw K r n))
  | 0 => by show K.mul _ K.zero = K.add K.one (K.neg K.one); lib_ring
  | n + 1 => by
    show K.mul (K.add K.one (K.neg r)) (K.add (sN K (fun k => LibRing.pw K r k) n) (LibRing.pw K r n))
      = K.add K.one (K.neg (K.mul (LibRing.pw K r n) r))
    rw [show K.mul (K.add K.one (K.neg r)) (K.add (sN K (fun k => LibRing.pw K r k) n) (LibRing.pw K r n))
      = K.add (K.mul (K.add K.one (K.neg r)) (sN K (fun k => LibRing.pw K r k) n))
          (K.mul (K.add K.one (K.neg r)) (LibRing.pw K r n)) from by lib_ring, geo_tele r n]
    lib_ring

theorem pow_nn (r : R) (h0 : O.le K.zero r) (h01 : O.le K.zero K.one) : ∀ n, O.le K.zero (LibRing.pw K r n)
  | 0 => h01
  | n + 1 => O.mul_nonneg _ _ (pow_nn r h0 h01 n) h0

theorem pow_le_one (r : R) (h0 : O.le K.zero r) (h1 : O.le r K.one) (h01 : O.le K.zero K.one) :
    ∀ n, O.le (LibRing.pw K r n) K.one
  | 0 => O.le_refl _
  | n + 1 => by
    have a : O.le (K.mul (LibRing.pw K r n) r) (K.mul K.one r) := O.mul_le_mul_right _ _ _ (pow_le_one r h0 h1 h01 n) h0
    exact O.le_trans _ _ _ a (le_congr K O (by lib_ring) rfl h1)

theorem geo_bound (r : R) (h0 : O.le K.zero r) (h1 : O.le r K.one) (h01 : O.le K.zero K.one) (n : Nat) :
    And (O.le K.zero (K.mul (K.add K.one (K.neg r)) (sN K (fun k => LibRing.pw K r k) n)))
      (O.le (K.mul (K.add K.one (K.neg r)) (sN K (fun k => LibRing.pw K r k) n)) K.one) := by
  rw [geo_tele]
  have hp := pow_le_one K O r h0 h1 h01 n
  have hn := pow_nn K O r h0 h01 n
  refine ⟨le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hp (O.le_refl (K.neg (LibRing.pw K r n)))), ?_⟩
  exact le_congr K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ (O.le_refl K.one) (le_neg K O hn))

theorem bnd_sN (c x : Nat → R) (h : ∀ k, Bnd K O (c k) (x k)) (h00 : O.le K.zero K.zero) :
    ∀ n, Bnd K O (sN K c n) (sN K x n)
  | 0 => bnd_zero K O h00
  | n + 1 => bnd_add K O (bnd_sN c x h h00 n) (h n)

/-- **Geometric domination of a partial sum.** -/
theorem geo_dom (c r : R) (x : Nat → R) (hc : O.le K.zero c) (h0 : O.le K.zero r) (h1 : O.le r K.one)
    (h01 : O.le K.zero K.one) (h : ∀ k, Bnd K O (K.mul c (LibRing.pw K r k)) (x k)) (n : Nat) :
    Bnd K O c (K.mul (K.add K.one (K.neg r)) (sN K x n)) := by
  have hs := bnd_sN K O _ x h (O.le_refl K.zero) n
  have h1r : O.le K.zero (K.add K.one (K.neg r)) :=
    le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h1 (O.le_refl (K.neg r)))
  have hsc := bnd_scale K O h1r hs
  have e : ∀ m, sN K (fun k => K.mul c (LibRing.pw K r k)) m = K.mul c (sN K (fun k => LibRing.pw K r k) m) := by
    intro m
    induction m with
    | zero => show K.zero = K.mul c K.zero; lib_ring
    | succ m ih =>
      show K.add (sN K (fun k => K.mul c (LibRing.pw K r k)) m) (K.mul c (LibRing.pw K r m))
        = K.mul c (K.add (sN K (fun k => LibRing.pw K r k) m) (LibRing.pw K r m))
      rw [ih]; lib_ring
  rw [e] at hsc
  have hb := (geo_bound K O r h0 h1 h01 n).2
  have hmono : O.le (K.mul (K.add K.one (K.neg r)) (K.mul c (sN K (fun k => LibRing.pw K r k) n))) c := by
    have a := O.mul_le_mul_right _ _ _ hb hc
    exact le_congr K O (by lib_ring) (by lib_ring) a
  exact bnd_mono K O hmono hsc
end

end LibORingGeo

#print axioms LibORingGeo.geo_tele
#print axioms LibORingGeo.pow_nn
#print axioms LibORingGeo.pow_le_one
#print axioms LibORingGeo.geo_bound
#print axioms LibORingGeo.bnd_sN
#print axioms LibORingGeo.geo_dom
