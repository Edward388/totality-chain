/-
  lib/ChiEulerLow.lean — T46 shared library: two-sided bounds for local Euler factors of SU(2)/GL2 characters under the
  Ramanujan–Deligne hypothesis (no zeros in 0 ≤ σ s < 1).
    euler_lo, euler_hi   |t| ≤ 2σ, s ≥ 0  ⇒  (1 − σs)^2 ≤ 1 − t s + σ^2 s^2 ≤ (1 + σs)^2
    q2_lo                t^2 ≤ 4d, X ≥ 0  ⇒  (1 − dX)^2 ≤ 1 − (t^2 − 2d) X + d^2 X^2           (Sym^2 factor)
    q3_lo                moreover d X ≤ 1  ⇒  (1 − dX)^3 ≤ Q3(X)                                 (Rankin–Selberg factor)
    qj_lo                |t| ≤ 2σ  ⇒  (1 − σ^j X)^2 ≤ 1 − p_j X + (σ^2)^j X^2                   (Adams factor)
    qeuler_lo            over Q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RSPair

namespace LibChiEulerLow
open DetChain YMChain LibORingBnd LibORingGeo LibORingMom2 LibRing LibChiStepJ LibChiRamLin

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem euler_lo (σ t s : R) (ht : Bnd K O (K.add σ σ) t) (hs : O.le K.zero s) :
    O.le (K.mul (om K (K.mul σ s)) (om K (K.mul σ s))) (LibChiEuler.E K t (K.mul σ σ) s) := by
  have h : O.le K.zero (K.add (K.add σ σ) (K.neg t)) := le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ ht.2 (O.le_refl (K.neg t)))
  have hm := O.mul_nonneg _ _ h hs
  have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (om K (K.mul σ s)) (om K (K.mul σ s)))) hm
  exact le_congr K O (by lib_ring) (by unfold om LibChiEuler.E; lib_ring) this

theorem euler_hi (σ t s : R) (ht : Bnd K O (K.add σ σ) t) (hs : O.le K.zero s) :
    O.le (LibChiEuler.E K t (K.mul σ σ) s) (K.mul (K.add K.one (K.mul σ s)) (K.add K.one (K.mul σ s))) := by
  have h : O.le K.zero (K.add t (K.add σ σ)) := le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ ht.1 (O.le_refl (K.add σ σ)))
  have hm := O.mul_nonneg _ _ h hs
  have := O.add_le_add _ _ _ _ (O.le_refl (LibChiEuler.E K t (K.mul σ σ) s)) hm
  exact le_congr K O (by lib_ring) (by unfold LibChiEuler.E; lib_ring) this

theorem q2_lo (t d X : R) (h : O.le (K.mul t t) (K.add (K.add d d) (K.add d d))) (hX : O.le K.zero X) :
    O.le (K.mul (om K (K.mul d X)) (om K (K.mul d X)))
      (LibChiEvenOdd.Q2 K (LibChiEvenOdd.v K t d) (K.mul d d) X) := by
  have h4 : O.le K.zero (K.add (K.add (K.add d d) (K.add d d)) (K.neg (K.mul t t))) :=
    le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h (O.le_refl (K.neg (K.mul t t))))
  have hm := O.mul_nonneg _ _ h4 hX
  have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (om K (K.mul d X)) (om K (K.mul d X)))) hm
  exact le_congr K O (by lib_ring) (by unfold om LibChiEvenOdd.Q2 LibChiEvenOdd.v; lib_ring) this

theorem q3_lo (t d X : R) (h : O.le (K.mul t t) (K.add (K.add d d) (K.add d d))) (hX : O.le K.zero X)
    (hr : O.le (K.mul d X) K.one) :
    O.le (K.mul (om K (K.mul d X)) (K.mul (om K (K.mul d X)) (om K (K.mul d X))))
      (LibRSChiSq.Q3 K (LibRSChiSq.u K t d) (K.mul d (LibRSChiSq.u K t d)) (K.mul d (K.mul d d)) X) := by
  rw [LibRSChiSq.rs_split2]
  have ho := om_nn K O (K.mul d X) hr
  have h2 := q2_lo K O t d X h hX
  have := O.mul_le_mul_right _ _ _ h2 ho
  refine le_congr K O (by lib_ring) ?_ this
  unfold om LibChiEvenOdd.Q2 LibChiEvenOdd.v; lib_ring

theorem qj_lo (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (σ t X : R) (j : Nat) (hσ : O.le K.zero σ)
    (ht : Bnd K O (K.add σ σ) t) (hX : O.le K.zero X) (h01 : O.le K.zero K.one) :
    O.le (K.mul (om K (K.mul (LibRing.pw K σ j) X)) (om K (K.mul (LibRing.pw K σ j) X)))
      (LibChiEvenOdd.Q2 K (pa K t (K.mul σ σ) j) (LibRing.pw K (K.mul σ σ) j) X) := by
  have hp : O.le (pa K t (K.mul σ σ) j) (K.add (LibRing.pw K σ j) (LibRing.pw K σ j)) := by
    cases j with
    | zero =>
      show O.le (K.add K.one K.one) (K.add K.one K.one); exact O.le_refl _
    | succ j => exact (pa_lin K O hdec σ t hσ ht h01 j).2
  have h : O.le K.zero (K.add (K.add (LibRing.pw K σ j) (LibRing.pw K σ j)) (K.neg (pa K t (K.mul σ σ) j))) :=
    le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hp (O.le_refl (K.neg (pa K t (K.mul σ σ) j))))
  have hm := O.mul_nonneg _ _ h hX
  have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (om K (K.mul (LibRing.pw K σ j) X)) (om K (K.mul (LibRing.pw K σ j) X)))) hm
  refine le_congr K O (by lib_ring) ?_ this
  rw [LibORingRecGeo.pw_mul]; unfold om LibChiEvenOdd.Q2; lib_ring
end

open LibRat LibRatORing in
theorem qeuler_lo (σ t s : Q) (ht : Bnd ratR ratO (ratR.add σ σ) t) (hs : ratO.le ratR.zero s) :
    ratO.le (ratR.mul (om ratR (ratR.mul σ s)) (om ratR (ratR.mul σ s))) (LibChiEuler.E ratR t (ratR.mul σ σ) s) :=
  euler_lo ratR ratO σ t s ht hs

end LibChiEulerLow

#print axioms LibChiEulerLow.euler_lo
#print axioms LibChiEulerLow.euler_hi
#print axioms LibChiEulerLow.q2_lo
#print axioms LibChiEulerLow.q3_lo
#print axioms LibChiEulerLow.qj_lo
#print axioms LibChiEulerLow.qeuler_lo
