/-
  ym/ObsCen — T45C-g5 step g5-8: the centred Cauchy–Schwarz form of ym/CSCen.cen_formErr for an abstract
  time-indexed observable O : Nat → MP (as in ym/ObsForm: lower-half variables hV, reflection hθ, bound hB and the
  translation-reflection symmetry hsym).  With z = Z_N(1), m_t = Z_N(O t), c(s, t) = Z_N(O s · O t) and
  Γ = CSCen.gam z m_s m_t c:
      FormErr Γ(a, b) Γ(a, b′) Γ(a′, b′) ((p_z + μ)² T_N)        (|m_a|, |m_{a′}| ≤ μ, z = ±p_z),
  the centred form matched by the connected-correlation clustering of ym/ObsClus.
    m_reflO       m_b = m_a for the mirror b of a
    obs_cenErr    the centred form
  Lean 4 core only, no axioms.
-/
import ym.CSCen
import ym.ObsForm

namespace ObsCen

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP WSplit
  TorusSh TorusRefl LatPlaq PlaqShift QForm LatVars ThetaDep CSPlaq CSCen

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- m_b = m_a for the mirror b of a -/
theorem m_reflO (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hB : 0 < 2 * G.N * G.N) (K : Nat) (β : Q)
    (N : Nat) (A : MP) (hA : VarsIn (PL G.N (K + 1)) A) (B : MP)
    (hθ : PEq (subst (LatLim.sθL G.N (K + 1)) A) B) :
    ZNG G h (K + 1) β B N = ZNG G h (K + 1) β A N := by
  rw [← zng_peq G h hh _ β _ _ hθ N]
  exact ThetaAgree.zng_reflL G h hh hgrp hOX (K + 1) hB β _ hA N

include hh in
/-- **the centred reflection form of an abstract observable**: FormErr Γ(a, b) Γ(a, b′) Γ(a′, b′) ((p_z + μ)² T_N) -/
theorem obs_cenErr (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (O : Nat → MP) (w : Nat)
    (hV : ∀ t, t + w < K + 1 → VarsIn (PL G.N (K + 1)) (O t))
    (hθ : ∀ a b, a + w < K + 1 → a + b + 1 = 2 * K + 2 → PEq (subst (LatLim.sθL G.N (K + 1)) (O a)) (O b))
    (hBd : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (hsym : ∀ a1 a2 b1 b2 k, a1 + k = a2 → a2 + w < K + 1 → a1 + b1 + 1 = 2 * K + 2 → a2 + b2 + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O a1) (O b2)) N = ZNG G h (K + 1) β (mpMul (O a2) (O b1)) N)
    (a a' b b' k : Nat) (ha'w : a' + w < K + 1) (hk : a + k = a') (e : a + b + 1 = 2 * K + 2) (e' : a' + b' + 1 = 2 * K + 2)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (O a) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (O a) N) μ)
    (hm1' : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (O a') N))
    (hm2' : ratO.le (ZNG G h (K + 1) β (O a') N) μ) :
    CSErrQ.FormErr
      (gam (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (O a) N)
        (ZNG G h (K + 1) β (O b) N)
        (ZNG G h (K + 1) β (mpMul (O a) (O b)) N))
      (gam (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (O a) N)
        (ZNG G h (K + 1) β (O b') N)
        (ZNG G h (K + 1) β (mpMul (O a) (O b')) N))
      (gam (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (O a') N)
        (ZNG G h (K + 1) β (O b') N)
        (ZNG G h (K + 1) β (mpMul (O a') (O b')) N))
      (ratR.mul (ratR.mul (ratR.add pz μ) (ratR.add pz μ)) (LatLimU.TN (K + 1) β N)) := by
  intro x y px py hpx hpy ex ey
  have ha' : a' < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right a' w) ha'w
  have haw : a + w < K + 1 := Nat.lt_of_le_of_lt (Nat.add_le_add_right (hk ▸ Nat.le_add_right a k) w) ha'w
  have ha : a < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right a w) haw
  have hb : b < 2 * (K + 1) := Nat.le.intro (show b + 1 + a = 2 * (K + 1) from
    (show b + 1 + a = a + b + 1 by lib_nat).trans e)
  have hb' : b' < 2 * (K + 1) := Nat.le.intro (show b' + 1 + a' = 2 * (K + 1) from
    (show b' + 1 + a' = a' + b' + 1 by lib_nat).trans e')
  have hK2 : K + 1 ≤ 2 * (K + 1) := Nat.le.intro (show K + 1 + (K + 1) = 2 * (K + 1) by lib_nat)
  have ha2 : a < 2 * (K + 1) := Nat.lt_of_lt_of_le ha hK2
  have ha2' : a' < 2 * (K + 1) := Nat.lt_of_lt_of_le ha' hK2
  have hpx' : ratO.le ratR.zero px := nn_of_eq (by unfold sub; lib_ring) hpx
  have hpy' : ratO.le ratR.zero py := nn_of_eq (by unfold sub; lib_ring) hpy
  -- the observables
  have vA : VarsIn (PL G.N (K + 1)) (O a) := hV a haw
  have vB : VarsIn (PL G.N (K + 1)) (O a') := hV a' ha'w
  have bA := hBd a ha2
  have bB := hBd a' ha2'
  have bb := hBd b hb
  have bb' := hBd b' hb'
  have tA := hθ a b haw e
  have tB := hθ a' b' ha'w e'
  -- the coefficients X = z x, Y = z y, V = −(x m_a + y m_a′)
  generalize ez' : ZNG G h (K + 1) β (mpC oneQ) N = z at ez
  generalize ema : ZNG G h (K + 1) β (O a) N = ma at hm1 hm2
  generalize ema' : ZNG G h (K + 1) β (O a') N = ma' at hm1' hm2'
  have sX := sgn_mul z x pz px ez ex
  have sY := sgn_mul z y pz py ez ey
  have hX : ratO.le ratR.zero (ratR.mul pz px) := ratO.mul_nonneg _ _ hpz hpx'
  have hY : ratO.le ratR.zero (ratR.mul pz py) := ratO.mul_nonneg _ _ hpz hpy'
  have u1 := mul_bnd x px ma μ hpx' ex hm1 hm2
  have u2 := mul_bnd y py ma' μ hpy' ey hm1' hm2'
  have v1 : ratO.le (ratR.neg (ratR.add (ratR.mul px μ) (ratR.mul py μ)))
      (ratR.neg (ratR.add (ratR.mul x ma) (ratR.mul y ma'))) :=
    nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ u1.2 u2.2)
  have v2 : ratO.le (ratR.neg (ratR.add (ratR.mul x ma) (ratR.mul y ma')))
      (ratR.add (ratR.mul px μ) (ratR.mul py μ)) :=
    nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ u1.1 u2.1)
  have bF := bd_cen G h hh (K + 1) _ _ _ _
    (bd_lin G h hh (K + 1) (ratR.mul z x) (ratR.mul z y) _ _ hX hY sX sY _ _ bA bB) v1 v2
  have bθ := bd_cen G h hh (K + 1) _ _ _ _
    (bd_lin G h hh (K + 1) (ratR.mul z x) (ratR.mul z y) _ _ hX hY sX sY _ _ bb bb') v1 v2
  have tF := peq_lin2 _ oneQ (ratR.neg (ratR.add (ratR.mul x ma) (ratR.mul y ma'))) _ _ _ _
    (peq_lin2 _ (ratR.mul z x) (ratR.mul z y) _ _ _ _ tA tB) (peq_one (LatLim.sθL G.N (K + 1)))
  have bTF := LatBd.bd_ev G h hh (K + 1) _ _ _ (fun ρ => (tF ρ).symm) bθ
  have hC := BoundE.bd_mul ratR ratO _ _ _ _ _ bF bTF
  have hF : VarsIn (PL G.N (K + 1)) (lin2 oneQ (ratR.neg (ratR.add (ratR.mul x ma) (ratR.mul y ma')))
      (lin2 (ratR.mul z x) (ratR.mul z y) (O a) (O a'))
      (mpC oneQ)) :=
    vars_lin2 _ _ _ _ _ (vars_lin2 _ _ _ _ _ vA vB) (vars_C _ oneQ)
  have rp := LatLimU.rp_wilsonU G h hh hgrp hOX hN (K + 1) β hβ _ hF _ hC N
  rw [zng_cen2 G h hh hgrp hOX (K + 1) hB β _ _ vA vB, ema, ema', ez'] at rp
  have zA : ZNG G h (K + 1) β (mpMul (O a)
      (subst (LatLim.sθL G.N (K + 1)) (O a))) N =
      ZNG G h (K + 1) β (mpMul (O a) (O b)) N :=
    zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tA) N
  have zAB : ZNG G h (K + 1) β (mpMul (O a)
      (subst (LatLim.sθL G.N (K + 1)) (O a'))) N =
      ZNG G h (K + 1) β (mpMul (O a) (O b')) N :=
    zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tB) N
  have zBA : ZNG G h (K + 1) β (mpMul (O a')
      (subst (LatLim.sθL G.N (K + 1)) (O a))) N =
      ZNG G h (K + 1) β (mpMul (O a) (O b')) N := by
    rw [zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tA) N]
    exact (hsym a a' b b' k hk ha'w e e').symm
  have zB : ZNG G h (K + 1) β (mpMul (O a')
      (subst (LatLim.sθL G.N (K + 1)) (O a'))) N =
      ZNG G h (K + 1) β (mpMul (O a') (O b')) N :=
    zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tB) N
  rw [zA, zAB, zBA, zB] at rp
  have mb := m_reflO G h hh hgrp hOX hB K β N (O a) vA (O b) tA
  have mb' := m_reflO G h hh hgrp hOX hB K β N (O a') vB (O b') tB
  rw [ema] at mb
  rw [ema'] at mb'
  rw [mb, mb']
  try rw [ez']
  try rw [ema]
  try rw [ema']
  unfold ApproxCS.qf gam
  generalize ZNG G h (K + 1) β (mpMul (O a) (O b)) N = p
    at rp ⊢
  generalize ZNG G h (K + 1) β (mpMul (O a) (O b')) N = q
    at rp ⊢
  generalize ZNG G h (K + 1) β (mpMul (O a') (O b')) N = r
    at rp ⊢
  generalize LatLimU.TN (K + 1) β N = T at rp ⊢
  exact nn_of_eq (by unfold sub; trace_state; q_ring) rp


end

end ObsCen

#print axioms ObsCen.m_reflO
#print axioms ObsCen.obs_cenErr
