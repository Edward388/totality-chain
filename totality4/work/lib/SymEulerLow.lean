/-
  lib/SymEulerLow.lean — T46 shared library: the local Sym^3 and Sym^4 factors of an SU(2)/GL2 parameter, their splitting
  into Adams factors, and lower bounds under the Ramanujan–Deligne hypothesis.
    sym3_split    Π_(i≤3) (1 − a^(3−i) b^i X) = (1 − (a^3 + b^3) X + (ab)^3 X^2)(1 − ab(a + b) X + (ab)^3 X^2)
    L3, sym3_coef L3 = Q(p_3)·(1 − d t X + d^3 X^2) = 1 − (t^3 − 2dt) X + (d t^4 − 3 d^2 t^2 + 2 d^3) X^2 − d^3 (t^3 − 2dt) X^3 + d^6 X^4
    sym3_lo       |t| ≤ 2σ, X ≥ 0  ⇒  (1 − σ^3 X)^4 ≤ L3(t, σ^2, X)
    sym4_split    Π_(i≤4) (1 − a^(4−i) b^i X) = (1 − (a^4 + b^4) X + (ab)^4 X^2)(1 − ab(a^2 + b^2) X + (ab)^4 X^2)(1 − (ab)^2 X)
    L4, sym4_lo   |t| ≤ 2σ, X ≥ 0, σ^4 X ≤ 1  ⇒  (1 − σ^4 X)^5 ≤ L4(t, σ^2, X)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChiEulerLow

namespace LibSymEulerLow
open DetChain YMChain LibORingBnd LibORingGeo LibORingMom2 LibRing LibChiStepJ LibChiRamLin

section
variable {R : Type} (K : DetChain.CRing R)

def f1 (r X : R) : R := K.add K.one (K.neg (K.mul r X))

theorem sym3_split (a b X : R) :
    K.mul (K.mul (K.mul (f1 K (K.mul a (K.mul a a)) X) (f1 K (K.mul (K.mul a a) b) X)) (f1 K (K.mul a (K.mul b b)) X)) (f1 K (K.mul b (K.mul b b)) X)
      = K.mul (LibChiEvenOdd.Q2 K (K.add (K.mul a (K.mul a a)) (K.mul b (K.mul b b))) (K.mul (K.mul a b) (K.mul (K.mul a b) (K.mul a b))) X)
          (LibChiEvenOdd.Q2 K (K.mul (K.mul a b) (K.add a b)) (K.mul (K.mul a b) (K.mul (K.mul a b) (K.mul a b))) X) := by
  unfold f1 LibChiEvenOdd.Q2; lib_ring

/-- the Sym^3 factor in t, d. -/
def L3 (t d X : R) : R :=
  K.mul (LibChiEvenOdd.Q2 K (pa K t d 3) (LibRing.pw K d 3) X) (LibChiEvenOdd.Q2 K (K.mul d t) (LibRing.pw K d 3) X)

theorem sym3_coef (t d X : R) :
    L3 K t d X = K.add (K.add (K.add (K.add K.one
        (K.neg (K.mul (K.add (K.mul t (K.mul t t)) (K.neg (K.mul (K.add d d) t))) X)))
        (K.mul (K.add (K.add (K.mul d (K.mul (K.mul t t) (K.mul t t))) (K.neg (K.mul (K.add d (K.add d d)) (K.mul d (K.mul t t)))))
          (K.mul (K.add d d) (K.mul d d))) (K.mul X X)))
        (K.neg (K.mul (K.mul (K.mul d (K.mul d d)) (K.add (K.mul t (K.mul t t)) (K.neg (K.mul (K.add d d) t)))) (K.mul X (K.mul X X)))))
        (K.mul (K.mul (K.mul d (K.mul d d)) (K.mul d (K.mul d d))) (K.mul (K.mul X X) (K.mul X X))) := by
  unfold L3; rw [pa_three]
  show K.mul (LibChiEvenOdd.Q2 K _ (K.mul (K.mul (K.mul K.one d) d) d) X) (LibChiEvenOdd.Q2 K _ (K.mul (K.mul (K.mul K.one d) d) d) X) = _
  unfold LibChiEvenOdd.Q2; lib_ring

theorem sym4_split (a b X : R) :
    K.mul (K.mul (K.mul (K.mul (f1 K (K.mul (K.mul a a) (K.mul a a)) X) (f1 K (K.mul (K.mul a a) (K.mul a b)) X))
      (f1 K (K.mul (K.mul a a) (K.mul b b)) X)) (f1 K (K.mul (K.mul a b) (K.mul b b)) X)) (f1 K (K.mul (K.mul b b) (K.mul b b)) X)
      = K.mul (K.mul (LibChiEvenOdd.Q2 K (K.add (K.mul (K.mul a a) (K.mul a a)) (K.mul (K.mul b b) (K.mul b b)))
            (K.mul (K.mul (K.mul a b) (K.mul a b)) (K.mul (K.mul a b) (K.mul a b))) X)
          (LibChiEvenOdd.Q2 K (K.mul (K.mul a b) (K.add (K.mul a a) (K.mul b b)))
            (K.mul (K.mul (K.mul a b) (K.mul a b)) (K.mul (K.mul a b) (K.mul a b))) X))
          (f1 K (K.mul (K.mul a b) (K.mul a b)) X) := by
  unfold f1 LibChiEvenOdd.Q2; lib_ring

/-- the Sym^4 factor in t, d. -/
def L4 (t d X : R) : R :=
  K.mul (K.mul (LibChiEvenOdd.Q2 K (pa K t d 4) (LibRing.pw K d 4) X) (LibChiEvenOdd.Q2 K (K.mul d (pa K t d 2)) (LibRing.pw K d 4) X))
    (f1 K (K.mul d d) X)
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sq_mono {a b c d : R} (ha : O.le K.zero a) (hc : O.le K.zero c) (hab : O.le a b) (hcd : O.le c d) :
    O.le (K.mul a c) (K.mul b d) := LibORingShrink.mul_mono K O ha hc hab hcd

/-- **Sym^3 factor under the Deligne bound.** -/
theorem sym3_lo (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (σ t X : R) (hσ : O.le K.zero σ)
    (ht : Bnd K O (K.add σ σ) t) (hX : O.le K.zero X) (h01 : O.le K.zero K.one) :
    O.le (K.mul (K.mul (om K (K.mul (LibRing.pw K σ 3) X)) (om K (K.mul (LibRing.pw K σ 3) X)))
        (K.mul (om K (K.mul (LibRing.pw K σ 3) X)) (om K (K.mul (LibRing.pw K σ 3) X))))
      (L3 K t (K.mul σ σ) X) := by
  have hA := LibChiEulerLow.qj_lo K O hdec σ t X 3 hσ ht hX h01
  have hB : O.le (K.mul (om K (K.mul (LibRing.pw K σ 3) X)) (om K (K.mul (LibRing.pw K σ 3) X)))
      (LibChiEvenOdd.Q2 K (K.mul (K.mul σ σ) t) (LibRing.pw K (K.mul σ σ) 3) X) := by
    have h : O.le K.zero (K.add (K.add σ σ) (K.neg t)) := le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ ht.2 (O.le_refl (K.neg t)))
    have hm := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hσ hσ) h) hX
    have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (om K (K.mul (LibRing.pw K σ 3) X)) (om K (K.mul (LibRing.pw K σ 3) X)))) hm
    refine le_congr K O (by lib_ring) ?_ this
    show _ = LibChiEvenOdd.Q2 K (K.mul (K.mul σ σ) t) (K.mul (K.mul (K.mul K.one (K.mul σ σ)) (K.mul σ σ)) (K.mul σ σ)) X
    unfold om LibChiEvenOdd.Q2
    show _ = K.add (K.add K.one (K.neg (K.mul (K.mul (K.mul σ σ) t) X)))
      (K.mul (K.mul (K.mul (K.mul K.one (K.mul σ σ)) (K.mul σ σ)) (K.mul σ σ)) (K.mul X X))
    show K.add (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul (K.mul K.one σ) σ) σ) X))) (K.add K.one (K.neg (K.mul (K.mul (K.mul (K.mul K.one σ) σ) σ) X))))
      (K.mul (K.mul (K.mul σ σ) (K.add (K.add σ σ) (K.neg t))) X) = _
    lib_ring
  exact sq_mono K O (LibChiPell.sq_nn K O _) (LibChiPell.sq_nn K O _) hA hB

/-- **Sym^4 factor under the Deligne bound.** -/
theorem sym4_lo (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (σ t X : R) (hσ : O.le K.zero σ)
    (ht : Bnd K O (K.add σ σ) t) (hX : O.le K.zero X) (hr : O.le (K.mul (LibRing.pw K σ 4) X) K.one) (h01 : O.le K.zero K.one) :
    O.le (K.mul (K.mul (K.mul (om K (K.mul (LibRing.pw K σ 4) X)) (om K (K.mul (LibRing.pw K σ 4) X)))
        (K.mul (om K (K.mul (LibRing.pw K σ 4) X)) (om K (K.mul (LibRing.pw K σ 4) X)))) (om K (K.mul (LibRing.pw K σ 4) X)))
      (L4 K t (K.mul σ σ) X) := by
  have hA := LibChiEulerLow.qj_lo K O hdec σ t X 4 hσ ht hX h01
  have hp2 : O.le (pa K t (K.mul σ σ) 2) (K.add (LibRing.pw K σ 2) (LibRing.pw K σ 2)) := (pa_lin K O hdec σ t hσ ht h01 1).2
  have hB : O.le (K.mul (om K (K.mul (LibRing.pw K σ 4) X)) (om K (K.mul (LibRing.pw K σ 4) X)))
      (LibChiEvenOdd.Q2 K (K.mul (K.mul σ σ) (pa K t (K.mul σ σ) 2)) (LibRing.pw K (K.mul σ σ) 4) X) := by
    have h : O.le K.zero (K.add (K.add (LibRing.pw K σ 2) (LibRing.pw K σ 2)) (K.neg (pa K t (K.mul σ σ) 2))) :=
      le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hp2 (O.le_refl (K.neg (pa K t (K.mul σ σ) 2))))
    have hm := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hσ hσ) h) hX
    have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (om K (K.mul (LibRing.pw K σ 4) X)) (om K (K.mul (LibRing.pw K σ 4) X)))) hm
    refine le_congr K O (by lib_ring) ?_ this
    rw [LibORingRecGeo.pw_mul]
    unfold om LibChiEvenOdd.Q2
    show K.add (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul K.one σ) σ) σ) σ) X)))
        (K.add K.one (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul K.one σ) σ) σ) σ) X))))
      (K.mul (K.mul (K.mul σ σ) (K.add (K.add (K.mul (K.mul K.one σ) σ) (K.mul (K.mul K.one σ) σ)) (K.neg (pa K t (K.mul σ σ) 2)))) X)
      = K.add (K.add K.one (K.neg (K.mul (K.mul (K.mul σ σ) (pa K t (K.mul σ σ) 2)) X)))
        (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one σ) σ) σ) σ) (K.mul (K.mul (K.mul (K.mul K.one σ) σ) σ) σ)) (K.mul X X))
    generalize pa K t (K.mul σ σ) 2 = P
    lib_ring
  have hC : O.le (om K (K.mul (LibRing.pw K σ 4) X)) (f1 K (K.mul (K.mul σ σ) (K.mul σ σ)) X) := by
    have : om K (K.mul (LibRing.pw K σ 4) X) = f1 K (K.mul (K.mul σ σ) (K.mul σ σ)) X := by
      unfold om f1; show K.add K.one (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul K.one σ) σ) σ) σ) X)) = _; lib_ring
    rw [this]; exact O.le_refl _
  have hAB := sq_mono K O (LibChiPell.sq_nn K O _) (LibChiPell.sq_nn K O _) hA hB
  have h0 : O.le K.zero (K.mul (K.mul (om K (K.mul (LibRing.pw K σ 4) X)) (om K (K.mul (LibRing.pw K σ 4) X)))
      (K.mul (om K (K.mul (LibRing.pw K σ 4) X)) (om K (K.mul (LibRing.pw K σ 4) X)))) :=
    O.mul_nonneg _ _ (LibChiPell.sq_nn K O _) (LibChiPell.sq_nn K O _)
  exact sq_mono K O h0 (om_nn K O _ hr) hAB hC
end

end LibSymEulerLow

#print axioms LibSymEulerLow.sym3_split
#print axioms LibSymEulerLow.sym3_coef
#print axioms LibSymEulerLow.sym4_split
#print axioms LibSymEulerLow.sq_mono
#print axioms LibSymEulerLow.sym3_lo
#print axioms LibSymEulerLow.sym4_lo
