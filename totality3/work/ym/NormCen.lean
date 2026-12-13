/-
  ym/NormCen — T45C-g5 step 7: the centred correlation of ym/CSCen is the cube of the partition function times the
  normalised connected correlation.  For z ≠ 0 and i = 1/z,
      Γ(z, m_s, m_t, c) = z (z c − m_s m_t) = z³ (c/z − (m_s/z)(m_t/z)),
  and a gap inequality for Γ with errors E, e divides into the gap inequality for the normalised connected
  correlation ⟨U_s U_t⟩ − ⟨U_s⟩⟨U_t⟩ (expectations Z(F)/Z(1), as latSeqG of stmt/clay/WilsonG) with errors E/z³,
  e/z³:
      Γ_X + 2E ≤ r (Γ_Y + 2E) + e   ⇒   g_X + 2E i³ ≤ r (g_Y + 2E i³) + e i³    (z > 0).
    gam_norm   Γ = z³ g
    gap_norm   the division of the gap inequality
    form_scale the form hypothesis CSErrQ.FormErr p q r E scales: FormErr (s p) (s q) (s r) (s E) for s ≥ 0
               (so the Cauchy–Schwarz chain runs on the normalised correlations with error E/z³)
    clus_norm  the clustering bound abs(2(c z − m_s m_t)) ≤ X z² gives 2 g ≤ X for the normalised g = Γ/z³
    sc_le      x ≤ z + t, t ≤ η z, z > 0 ⇒ x/z ≤ 1 + η
    g_le       c′ ≤ A, abs m′_s, abs m′_t ≤ A ⇒ c′ − m′_s m′_t ≤ A + A²  (the normalised correlation is bounded)
    gam_le     abs of c, m_s, m_t ≤ z + 2T, 2T ≤ η z ⇒ Γ/z³ ≤ (1 + η) + (1 + η)²
    cs_scale   a step a² ≤ c0 a′ + δ of the chain scales: (s a)² ≤ (s c0)(s a′) + s² δ
  Lean 4 core only, no axioms.
-/
import ym.CSCen
import ym.CSErrQ
import ym.TMZ
import ym.RatioGap

namespace NormCen

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing

/-- the normalised connected correlation c/z − (m_s/z)(m_t/z) -/
def gN (z ms mt c : Q) : Q :=
  ratR.add (ratR.mul c (ratOF.inv z)) (ratR.neg (ratR.mul (ratR.mul ms (ratOF.inv z)) (ratR.mul mt (ratOF.inv z))))

theorem gam_norm (z ms mt c : Q) (hz : z ≠ ratR.zero) :
    CSCen.gam z ms mt c = ratR.mul (ratR.mul (ratR.mul z z) z) (gN z ms mt c) := by
  have i := ratOF.mul_inv z hz
  unfold CSCen.gam gN
  generalize ratOF.inv z = w at i ⊢
  calc ratR.mul z (ratR.add (ratR.mul z c) (ratR.neg (ratR.mul ms mt)))
      = ratR.add (ratR.mul (ratR.mul z z) (ratR.mul c ratR.one))
          (ratR.neg (ratR.mul (ratR.mul z ms) (ratR.mul mt (ratR.mul ratR.one ratR.one)))) := by lib_ring
    _ = ratR.add (ratR.mul (ratR.mul z z) (ratR.mul c (ratR.mul z w)))
          (ratR.neg (ratR.mul (ratR.mul z ms) (ratR.mul mt (ratR.mul (ratR.mul z w) (ratR.mul z w))))) := by rw [i]
    _ = _ := by lib_ring

/-- cube of the inverse -/
def i3 (z : Q) : Q := ratR.mul (ratR.mul (ratOF.inv z) (ratOF.inv z)) (ratOF.inv z)

theorem i3_nn (z : Q) (hz : ratO.le ratR.zero z) (hz0 : z ≠ ratR.zero) : ratO.le ratR.zero (i3 z) := by
  have n : ratPos.nn z := nn_of_eq (by unfold sub; lib_ring) hz
  have w : ratPos.nn (ratOF.inv z) := LibOF.nn_inv ratR ratPos ratOF z n hz0
  have w' : ratO.le ratR.zero (ratOF.inv z) := nn_of_eq (by unfold sub; lib_ring) w
  exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ w' w') w'

theorem cube_inv (z g : Q) (hz : z ≠ ratR.zero) :
    ratR.mul (ratR.mul (ratR.mul (ratR.mul z z) z) g) (i3 z) = g := by
  have i := ratOF.mul_inv z hz
  unfold i3
  generalize ratOF.inv z = w at i ⊢
  calc ratR.mul (ratR.mul (ratR.mul (ratR.mul z z) z) g) (ratR.mul (ratR.mul w w) w)
      = ratR.mul (ratR.mul (ratR.mul (ratR.mul z w) (ratR.mul z w)) (ratR.mul z w)) g := by lib_ring
    _ = g := by rw [i]; lib_ring

/-- **the gap inequality for the normalised connected correlation** -/
theorem gap_norm (z msX mtX cX msY mtY cY E r e : Q) (hz : ratO.le ratR.zero z) (hz0 : z ≠ ratR.zero)
    (hgap : ratO.le (ratR.add (CSCen.gam z msX mtX cX) (ratR.add E E))
      (ratR.add (ratR.mul r (ratR.add (CSCen.gam z msY mtY cY) (ratR.add E E))) e)) :
    ratO.le (ratR.add (gN z msX mtX cX) (ratR.add (ratR.mul E (i3 z)) (ratR.mul E (i3 z))))
      (ratR.add (ratR.mul r (ratR.add (gN z msY mtY cY) (ratR.add (ratR.mul E (i3 z)) (ratR.mul E (i3 z)))))
        (ratR.mul e (i3 z))) := by
  have hi := i3_nn z hz hz0
  have d := TMZ.nn_sub_of_le ratR ratO _ _ hgap
  rw [gam_norm z msX mtX cX hz0, gam_norm z msY mtY cY hz0] at d
  have m := ratO.mul_nonneg _ _ d hi
  have cX' := cube_inv z (gN z msX mtX cX) hz0
  have cY' := cube_inv z (gN z msY mtY cY) hz0
  generalize gN z msX mtX cX = gX at cX' m ⊢
  generalize gN z msY mtY cY = gY at cY' m ⊢
  generalize i3 z = j at cX' cY' m hi ⊢
  generalize ratR.mul (ratR.mul z z) z = z3 at cX' cY' m
  refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ m)
  calc ratR.mul (ratR.add (ratR.add (ratR.mul r (ratR.add (ratR.mul z3 gY) (ratR.add E E))) e)
          (ratR.neg (ratR.add (ratR.mul z3 gX) (ratR.add E E)))) j
      = ratR.add (ratR.add (ratR.mul r (ratR.add (ratR.mul (ratR.mul z3 gY) j) (ratR.add (ratR.mul E j) (ratR.mul E j))))
          (ratR.mul e j)) (ratR.neg (ratR.add (ratR.mul (ratR.mul z3 gX) j) (ratR.add (ratR.mul E j) (ratR.mul E j)))) := by
        lib_ring
    _ = _ := by rw [cX', cY']

/-- **the form hypothesis scales by a nonnegative factor** -/
theorem form_scale (p q r E s : Q) (hs : ratO.le ratR.zero s) (h : CSErrQ.FormErr p q r E) :
    CSErrQ.FormErr (ratR.mul s p) (ratR.mul s q) (ratR.mul s r) (ratR.mul s E) := by
  intro x y px py hpx hpy ex ey
  have t := TMZ.nn_sub_of_le ratR ratO _ _ (h x y px py hpx hpy ex ey)
  have m := ratO.mul_nonneg _ _ hs t
  refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ m)
  unfold ApproxCS.qf
  generalize ratR.add px py = w
  lib_ring

/-- **a Cauchy–Schwarz step scales** -/
theorem cs_scale (a c0 a' δ s : Q) (h : ratO.le (ratR.mul a a) (ratR.add (ratR.mul c0 a') δ)) :
    ratO.le (ratR.mul (ratR.mul s a) (ratR.mul s a))
      (ratR.add (ratR.mul (ratR.mul s c0) (ratR.mul s a')) (ratR.mul (ratR.mul s s) δ)) := by
  have t := TMZ.nn_sub_of_le ratR ratO _ _ h
  have m := ratO.mul_nonneg _ _ (HaarGenS.sq_nn s) t
  refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ m)
  lib_ring

/-- **normalised clustering**: abs(2(c z − m_s m_t)) ≤ X z² ⇒ Γ/z³ + Γ/z³ ≤ X -/
theorem clus_norm (z ms mt c X : Q) (hz : ratO.le ratR.zero z) (hz0 : z ≠ ratR.zero)
    (h : TMZ.AbsLe ratR ratO (ratR.mul X (ratR.mul z z))
      (ratR.add (ratR.add (ratR.mul c z) (ratR.neg (ratR.mul ms mt))) (ratR.add (ratR.mul c z) (ratR.neg (ratR.mul ms mt))))) :
    ratO.le (ratR.add (ratR.mul (CSCen.gam z ms mt c) (i3 z)) (ratR.mul (CSCen.gam z ms mt c) (i3 z))) X := by
  rw [gam_norm z ms mt c hz0, cube_inv z _ hz0]
  have i := ratOF.mul_inv z hz0
  have n : ratPos.nn z := nn_of_eq (by unfold sub; lib_ring) hz
  have w : ratPos.nn (ratOF.inv z) := LibOF.nn_inv ratR ratPos ratOF z n hz0
  have w' : ratO.le ratR.zero (ratOF.inv z) := nn_of_eq (by unfold sub; lib_ring) w
  have m := ratO.mul_nonneg _ _ h.2 (ratO.mul_nonneg _ _ w' w')
  unfold gN
  refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ m)
  generalize ratOF.inv z = v at i ⊢
  calc ratR.mul (ratR.add (ratR.mul X (ratR.mul z z)) (ratR.neg (ratR.add (ratR.add (ratR.mul c z)
          (ratR.neg (ratR.mul ms mt))) (ratR.add (ratR.mul c z) (ratR.neg (ratR.mul ms mt)))))) (ratR.mul v v)
      = ratR.add (ratR.mul X (ratR.mul (ratR.mul z v) (ratR.mul z v)))
          (ratR.neg (ratR.add (ratR.add (ratR.mul (ratR.mul c v) (ratR.mul z v)) (ratR.neg (ratR.mul (ratR.mul ms v) (ratR.mul mt v))))
            (ratR.add (ratR.mul (ratR.mul c v) (ratR.mul z v)) (ratR.neg (ratR.mul (ratR.mul ms v) (ratR.mul mt v)))))) := by
        lib_ring
    _ = _ := by rw [i]; lib_ring

/-- scaling an upper bound by 1/z -/
theorem sc_le (x z t η : Q) (hz : ratO.le ratR.zero z) (hz0 : z ≠ ratR.zero) (hx : ratO.le x (ratR.add z t))
    (ht : ratO.le t (ratR.mul η z)) :
    ratO.le (ratR.mul x (ratOF.inv z)) (ratR.add ratR.one η) := by
  have i := ratOF.mul_inv z hz0
  have n : ratPos.nn z := nn_of_eq (by unfold sub; lib_ring) hz
  have w : ratPos.nn (ratOF.inv z) := LibOF.nn_inv ratR ratPos ratOF z n hz0
  have w' : ratO.le ratR.zero (ratOF.inv z) := nn_of_eq (by unfold sub; lib_ring) w
  have d := TMZ.nn_add ratR ratO _ _ (TMZ.nn_sub_of_le ratR ratO _ _ hx) (TMZ.nn_sub_of_le ratR ratO _ _ ht)
  have m := ratO.mul_nonneg _ _ d w'
  refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ m)
  generalize ratOF.inv z = v at i ⊢
  calc ratR.mul (ratR.add (ratR.add (ratR.add z t) (ratR.neg x)) (ratR.add (ratR.mul η z) (ratR.neg t))) v
      = ratR.add (ratR.add (ratR.mul z v) (ratR.mul η (ratR.mul z v))) (ratR.neg (ratR.mul x v)) := by lib_ring
    _ = _ := by rw [i]; lib_ring

/-- the normalised correlation is bounded -/
theorem g_le (c ms mt A : Q) (hc : ratO.le c A) (hs1 : ratO.le (ratR.neg A) ms) (hs2 : ratO.le ms A)
    (ht1 : ratO.le (ratR.neg A) mt) (ht2 : ratO.le mt A) :
    ratO.le (ratR.add c (ratR.neg (ratR.mul ms mt))) (ratR.add A (ratR.mul A A)) := by
  have a1 := TMZ.nn_sub_of_le ratR ratO _ _ hs1
  have a2 := TMZ.nn_sub_of_le ratR ratO _ _ hs2
  have b1 := TMZ.nn_sub_of_le ratR ratO _ _ ht1
  have b2 := TMZ.nn_sub_of_le ratR ratO _ _ ht2
  have p := TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a2 b2) (ratO.mul_nonneg _ _ a1 b1)
  have q := TMZ.nn_sub_of_le ratR ratO _ _ hc
  have r := TMZ.nn_add ratR ratO _ _ q p
  refine RatioGap.le_of_sub ratR ratO _ _ ?_
  -- 2(A + A² − (c − ms mt)) = 2(A − c) + [(A − ms)(A − mt) + (ms + A)(mt + A)]
  have h2 : ratO.le ratR.zero (ratR.add (ratR.add (ratR.add A (ratR.mul A A)) (ratR.neg (ratR.add c (ratR.neg (ratR.mul ms mt))))) (ratR.add (ratR.add A (ratR.mul A A)) (ratR.neg (ratR.add c (ratR.neg (ratR.mul ms mt)))))) :=
    TMZ.nn_eq ratR ratO _ _ (by lib_ring) (TMZ.nn_add ratR ratO _ _ r q)
  cases ratO.le_total ratR.zero (ratR.add (ratR.add A (ratR.mul A A)) (ratR.neg (ratR.add c (ratR.neg (ratR.mul ms mt))))) with
  | inl hg => exact hg
  | inr hg =>
    have z2 := ratO.add_le_add _ _ _ _ (ratO.le_refl (ratR.add (ratR.add A (ratR.mul A A))
      (ratR.neg (ratR.add c (ratR.neg (ratR.mul ms mt)))))) hg
    rw [DetChain.add_zero'] at z2
    exact ratO.le_trans _ _ _ h2 z2

theorem neg_sc (x z t η : Q) (hz : ratO.le ratR.zero z) (hz0 : z ≠ ratR.zero)
    (hx : ratO.le (ratR.neg (ratR.add z t)) x) (ht : ratO.le t (ratR.mul η z)) :
    ratO.le (ratR.neg (ratR.add ratR.one η)) (ratR.mul x (ratOF.inv z)) := by
  have hx' : ratO.le (ratR.neg x) (ratR.add z t) := by
    have d := TMZ.nn_sub_of_le ratR ratO _ _ hx
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) d)
  have s := sc_le (ratR.neg x) z t η hz hz0 hx' ht
  have d := TMZ.nn_sub_of_le ratR ratO _ _ s
  exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) d)

/-- **the normalised centred correlation is bounded** -/
theorem gam_le (z ms mt c t η : Q) (hz : ratO.le ratR.zero z) (hz0 : z ≠ ratR.zero)
    (hc : ratO.le c (ratR.add z t))
    (hs1 : ratO.le (ratR.neg (ratR.add z t)) ms) (hs2 : ratO.le ms (ratR.add z t))
    (ht1 : ratO.le (ratR.neg (ratR.add z t)) mt) (ht2 : ratO.le mt (ratR.add z t))
    (hT : ratO.le t (ratR.mul η z)) :
    ratO.le (ratR.mul (i3 z) (CSCen.gam z ms mt c))
      (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) := by
  have e : ratR.mul (i3 z) (CSCen.gam z ms mt c) = gN z ms mt c := by
    rw [gam_norm z ms mt c hz0]
    have q := cube_inv z (gN z ms mt c) hz0
    refine Eq.trans ?_ q
    generalize i3 z = j
    generalize gN z ms mt c = g
    lib_ring
  rw [e]
  unfold gN
  exact g_le _ _ _ _ (sc_le c z t η hz hz0 hc hT) (neg_sc ms z t η hz hz0 hs1 hT) (sc_le ms z t η hz hz0 hs2 hT)
    (neg_sc mt z t η hz hz0 ht1 hT) (sc_le mt z t η hz hz0 ht2 hT)

end NormCen

#print axioms NormCen.gam_norm
#print axioms NormCen.gap_norm
#print axioms NormCen.form_scale
#print axioms NormCen.cs_scale
#print axioms NormCen.clus_norm
#print axioms NormCen.sc_le
#print axioms NormCen.g_le
#print axioms NormCen.neg_sc
#print axioms NormCen.gam_le
