/-
  ym/R2aHelp — T45, G56e-4b5 [T1] (R2a-1): small two-sided bound combinators for the generated remainder files.
      prod_bd   0 ≤ P, 0 ≤ Z ≤ 1, 0 ≤ δ ≤ D  ⇒  0 ≤ P(Zδ) ≤ PD
      pos_t     0 ≤ X ≤ B  ⇒  −kB ≤ kX ≤ kB            (k = cN k)
      neg_t     0 ≤ X ≤ B  ⇒  −kB ≤ −(kX) ≤ kB
      add2      −A ≤ a ≤ A, −B ≤ b ≤ B  ⇒  −(A + B) ≤ a + b ≤ A + B
      y_le      0 ≤ w ≤ 1, 0 ≤ x ≤ 1  ⇒  1 − w(1 − x)^{2i} ≤ (1 − w) + 2i·x  and  0 ≤ 1 − w(1 − x)^{2i}
  Lean 4 core only, no axioms.
-/
import ym.R2aErr
import ym.NegBin

namespace R2aHelp

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem prod_bd (P Z δ D : R) (hP : O.le K.zero P) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (hδ0 : O.le K.zero δ)
    (hδD : O.le δ D) : O.le K.zero (K.mul P (K.mul Z δ)) ∧ O.le (K.mul P (K.mul Z δ)) (K.mul P D) := by
  have hPd := O.mul_nonneg _ _ hP hδ0
  constructor
  · exact O.mul_nonneg _ _ hP (O.mul_nonneg _ _ hZ0 hδ0)
  · have t1 := O.mul_le_mul_right _ _ _ hZ1 hPd
    have t2 := PolyMono.mul_le_left K O P _ _ hP hδD
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) t2))
    · lib_ring
    · lib_ring

theorem pos_t (h1 : O.le K.zero K.one) (k : Nat) (X B : R) (hX : O.le K.zero X) (hXB : O.le X B) :
    O.le (K.neg (K.mul (cN K k) B)) (K.mul (cN K k) X) ∧ O.le (K.mul (cN K k) X) (K.mul (cN K k) B) := by
  have hk := BDom.cnn K O h1 k
  have hB : O.le K.zero B := O.le_trans _ _ _ hX hXB
  constructor
  · exact O.le_trans _ _ _ (R2aAbs.negnp K O _ (O.mul_nonneg _ _ hk hB)) (O.mul_nonneg _ _ hk hX)
  · exact PolyMono.mul_le_left K O _ _ _ hk hXB

theorem neg_t (h1 : O.le K.zero K.one) (k : Nat) (X B : R) (hX : O.le K.zero X) (hXB : O.le X B) :
    O.le (K.neg (K.mul (cN K k) B)) (K.neg (K.mul (cN K k) X)) ∧ O.le (K.neg (K.mul (cN K k) X)) (K.mul (cN K k) B) := by
  have hk := BDom.cnn K O h1 k
  have hB : O.le K.zero B := O.le_trans _ _ _ hX hXB
  constructor
  · exact R2aAbs.negle K O _ _ (PolyMono.mul_le_left K O _ _ _ hk hXB)
  · exact O.le_trans _ _ _ (R2aAbs.negnp K O _ (O.mul_nonneg _ _ hk hX)) (O.mul_nonneg _ _ hk hB)

theorem add2 (a b A B : R) (ha : O.le (K.neg A) a ∧ O.le a A) (hb : O.le (K.neg B) b ∧ O.le b B) :
    O.le (K.neg (K.add A B)) (K.add a b) ∧ O.le (K.add a b) (K.add A B) := by
  constructor
  · have s := O.add_le_add _ _ _ _ ha.1 hb.1
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) s
  · exact O.add_le_add _ _ _ _ ha.2 hb.2

theorem y_le (h1 : O.le K.zero K.one) (w x : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (i : Nat) :
    O.le (K.add K.one (K.neg (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i)))))
      (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x))
    ∧ O.le K.zero (K.add K.one (K.neg (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i))))) := by
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ hx1
  have hq1 : O.le (K.add K.one (K.neg x)) K.one := by
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (K.neg x))) hx0
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))
  have hb := BernSub.one_sub_pw K O _ hq0 hq1 (2 * i)
  have hp1 := BDom.pwL K O _ hq0 hq1 (2 * i)
  have hp0 := NegBin.pw_nn K O _ hq0 h1 (2 * i)
  constructor
  · -- 1 − wQ = (1 − w) + w(1 − Q) ≤ (1 − w) + (1 − Q) ≤ (1 − w) + 2i·x
    have hd := BDom.subNN K O _ _ hp1
    have t1 := O.mul_le_mul_right _ _ _ hw1 hd
    have t2 := O.le_trans _ _ _ t1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) hb)
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (K.neg w))) t2
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · generalize pwR K (K.add K.one (K.neg x)) (2 * i) = Q
      lib_ring
    · lib_ring
  · have t := O.mul_le_mul_right _ _ _ hw1 hp0
    have t' := O.le_trans _ _ _ t (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) hp1)
    exact BDom.subNN K O _ _ t'

theorem addnn (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) :=
  O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ ha hb)

theorem scale2 (c a A : R) (hc : O.le K.zero c) (h : O.le (K.neg A) a ∧ O.le a A) :
    O.le (K.neg (K.mul c A)) (K.mul c a) ∧ O.le (K.mul c a) (K.mul c A) := by
  constructor
  · exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (PolyMono.mul_le_left K O c _ _ hc h.1)
  · exact PolyMono.mul_le_left K O c _ _ hc h.2

/-- from 720·Lo ≤ 720·Q ≤ 720·Lo + E:  0 ≤ 720·Q − 720·Lo ≤ E -/
theorem gap (L Q E : R) (hl : O.le L Q) (hu : O.le Q (K.add L E)) :
    O.le K.zero (K.add Q (K.neg L)) ∧ O.le (K.add Q (K.neg L)) E := by
  constructor
  · exact BDom.subNN K O _ _ hl
  · have s := O.add_le_add _ _ _ _ hu (O.le_refl (K.neg L))
    exact O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring))

theorem rho_bd (h1 : O.le K.zero K.one) (w x : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (i r : Nat) :
    O.le K.zero (pwR K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i))) r)
    ∧ O.le (pwR K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i))) r) K.one := by
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ hx1
  have hq1 : O.le (K.add K.one (K.neg x)) K.one := by
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (K.neg x))) hx0
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))
  have hp0 := NegBin.pw_nn K O _ hq0 h1 (2 * i)
  have hp1 := BDom.pwL K O _ hq0 hq1 (2 * i)
  have hr0 : O.le K.zero (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i))) := O.mul_nonneg _ _ hw0 hp0
  have hr1 : O.le (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i))) K.one := by
    have t := O.mul_le_mul_right _ _ _ hw1 hp0
    exact O.le_trans _ _ _ t (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) hp1)
  exact ⟨NegBin.pw_nn K O _ hr0 h1 r, BDom.pwL K O _ hr0 hr1 r⟩

end R2aHelp

#print axioms R2aHelp.prod_bd
#print axioms R2aHelp.pos_t
#print axioms R2aHelp.neg_t
#print axioms R2aHelp.add2
#print axioms R2aHelp.y_le
#print axioms R2aHelp.addnn
#print axioms R2aHelp.scale2
#print axioms R2aHelp.gap
#print axioms R2aHelp.rho_bd
