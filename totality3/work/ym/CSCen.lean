/-
  ym/CSCen — T45C-g5 step 6d(i): the centred Cauchy–Schwarz form of the plaquette reflection pairing at a fixed
  truncation order N.  With z = Z_N(1), m_t = Z_N(w_t) and c(s, t) = Z_N(w_s · w_t), the centred correlation is
      Γ(s, t) = z (z c(s, t) − m_s m_t)
  (the pairing of the centred observables z w_s − m_s without division).  For lower times a ≤ a′ < H (a + k = a′)
  with mirrors b, b′ (a + b + 1 = 2H), the reflection positivity of ym/LatLimU applied to
      F = z x w_a + z y w_{a′} − (x m_a + y m_{a′}) · 1
  gives, for every rational x, y,
      x² Γ(a, b) + 2xy Γ(a, b′) + y² Γ(a′, b′) ≥ −(|x| + |y|)² (|z| + μ)² T_N     (|m_a|, |m_{a′}| ≤ μ),
  i.e. the error form CSErrQ.FormErr.  This is the form matched by the connected-correlation clustering of
  GapWilsonLim (Z(1) Z(U_p U_q) − Z(U_p) Z(U_q)), so the CS chain can use clustering directly.
    gam           the centred correlation Γ
    sgn_mul       z = ±p_z, x = ±p_x ⇒ z x = ±(p_z p_x)
    mul_bnd       |x m| ≤ p_x μ
    bd_cst        |c| ≤ A ⇒ the constant observable c is bounded by A (certified)
    bd_cen        the bound |1 · F′ + V · 1| ≤ |F′| + p_V
    peq_one       θ fixes the constant observable
    zng_cen2      Z_N(F θF) expanded into c, m, z
    m_refl        m_b = m_a for the mirror b of a (Z_N(θF) = Z_N(F))
    cen_formErr   FormErr Γ(a, b) Γ(a, b′) Γ(a′, b′) ((p_z + μ)² T_N)
  Lean 4 core only, no axioms.
-/
import ym.CSPlaq
import ym.ZCenter
import ym.CSErrQ

namespace CSCen

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP WSplit
  TorusSh TorusRefl LatPlaq PlaqShift QForm LatVars ThetaDep CSPlaq

/-- the centred correlation Γ = z (z c − m_s m_t) -/
def gam (z ms mt c : Q) : Q := ratR.mul z (ratR.add (ratR.mul z c) (ratR.neg (ratR.mul ms mt)))

theorem sgn_mul (z x pz px : Q) (ez : z = pz ∨ z = ratR.neg pz) (ex : x = px ∨ x = ratR.neg px) :
    ratR.mul z x = ratR.mul pz px ∨ ratR.mul z x = ratR.neg (ratR.mul pz px) := by
  cases ez with
  | inl e1 =>
    cases ex with
    | inl e2 => exact Or.inl (by rw [e1, e2])
    | inr e2 => exact Or.inr (by rw [e1, e2]; lib_ring)
  | inr e1 =>
    cases ex with
    | inl e2 => exact Or.inr (by rw [e1, e2]; lib_ring)
    | inr e2 => exact Or.inl (by rw [e1, e2]; lib_ring)

theorem mul_bnd (x px m μ : Q) (hpx : ratO.le ratR.zero px) (ex : x = px ∨ x = ratR.neg px)
    (hm1 : ratO.le (ratR.neg μ) m) (hm2 : ratO.le m μ) :
    ratO.le (ratR.neg (ratR.mul px μ)) (ratR.mul x m) ∧ ratO.le (ratR.mul x m) (ratR.mul px μ) := by
  have p : ratPos.nn px := nn_of_eq (by unfold sub; lib_ring) hpx
  have u := ratPos.nn_mul _ _ p hm1
  have v := ratPos.nn_mul _ _ p hm2
  cases ex with
  | inl e => rw [e]; exact ⟨nn_of_eq (by unfold sub; lib_ring) u, nn_of_eq (by unfold sub; lib_ring) v⟩
  | inr e => rw [e]; exact ⟨nn_of_eq (by unfold sub; lib_ring) v, nn_of_eq (by unfold sub; lib_ring) u⟩

theorem peq_one (s : Nat → MP) : PEq (subst s (mpC oneQ)) (mpC oneQ) := fun ρ => by
  rw [evP_subst]
  repeat rw [evP_C]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem bd_cst (L : Nat) (c A : Q) (h1 : ratO.le (ratR.neg A) c) (h2 : ratO.le c A) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh L) A ((HaarGenE.haarGen G h hh L).const c) := by
  have c1 := (HaarGenE.haarGen G h hh L).cert_const (ratR.add A (ratR.neg c)) (nn_of_eq (by unfold sub; lib_ring) h2)
  have c2 := (HaarGenE.haarGen G h hh L).cert_const (ratR.add A c) (nn_of_eq (by unfold sub; lib_ring) h1)
  constructor
  · exact (HaarGenE.haarGen G h hh L).cert_ext _ _ (fun w => by ev_norm <;> lib_ring) c1
  · exact (HaarGenE.haarGen G h hh L).cert_ext _ _ (fun w => by ev_norm <;> lib_ring) c2

include hh in
/-- the bound of the centred observable 1 · F′ + V · 1 -/
theorem bd_cen (H : Nat) (F' : MP) (V pF pV : Q)
    (hF : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) pF F')
    (h1 : ratO.le (ratR.neg pV) V) (h2 : ratO.le V pV) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (ratR.add pF pV) (lin2 oneQ V F' (mpC oneQ)) := by
  have b := BoundE.bd_add ratR ratO _ _ _ _ _ hF (bd_cst G h hh (nLinks H) V pV h1 h2)
  refine LatBd.bd_ev G h hh H _ _ _ (fun ρ => ?_) b
  show evP ρ (mpAdd F' (mpC V)) = evP ρ (lin2 oneQ V F' (mpC oneQ))
  unfold lin2
  repeat rw [evP_add]
  repeat rw [evP_mul]
  repeat rw [evP_C]
  generalize evP ρ F' = u
  q_ring

include hh in
/-- Z_N(F θF) for the centred observable, expanded -/
theorem zng_cen2 (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (H : Nat) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (A B : MP) (hA : VarsIn (PL G.N H) A) (hB' : VarsIn (PL G.N H) B) (X Y V : Q) (N : Nat) :
    ZNG G h H β (mpMul (lin2 oneQ V (lin2 X Y A B) (mpC oneQ))
        (subst (LatLim.sθL G.N H) (lin2 oneQ V (lin2 X Y A B) (mpC oneQ)))) N =
      ratR.add (ratR.add (ratR.mul (ratR.mul oneQ oneQ)
          (ratR.add (ratR.add (ratR.mul (ratR.mul X X) (ZNG G h H β (mpMul A (subst (LatLim.sθL G.N H) A)) N))
            (ratR.mul (ratR.mul X Y) (ratR.add (ZNG G h H β (mpMul A (subst (LatLim.sθL G.N H) B)) N)
              (ZNG G h H β (mpMul B (subst (LatLim.sθL G.N H) A)) N))))
            (ratR.mul (ratR.mul Y Y) (ZNG G h H β (mpMul B (subst (LatLim.sθL G.N H) B)) N))))
        (ratR.mul (ratR.mul oneQ V)
          (ratR.add (ratR.add (ratR.mul X (ZNG G h H β A N)) (ratR.mul Y (ZNG G h H β B N)))
            (ratR.add (ratR.mul X (ZNG G h H β A N)) (ratR.mul Y (ZNG G h H β B N))))))
        (ratR.mul (ratR.mul V V) (ZNG G h H β (mpC oneQ) N)) := by
  have hF : VarsIn (PL G.N H) (lin2 X Y A B) := vars_lin2 _ _ _ _ _ hA hB'
  have zc : ZNG G h H β (mpMul (lin2 oneQ V (lin2 X Y A B) (mpC oneQ))
        (subst (LatLim.sθL G.N H) (lin2 oneQ V (lin2 X Y A B) (mpC oneQ)))) N = _ :=
    ZCenter.zng_cen G h hh hgrp hOX H hB β (lin2 X Y A B) hF oneQ V N
  have zl : ZNG G h H β (lin2 X Y A B) N = ratR.add (ratR.mul X (ZNG G h H β A N)) (ratR.mul Y (ZNG G h H β B N)) := by
    unfold lin2
    rw [ZLin.zng_add G h hh, ZLin.zng_smul G h hh, ZLin.zng_smul G h hh]
  rw [zc, zl]
  have zq : ZNG G h H β (mpMul (lin2 X Y A B)
      (subst (ThetaDep.sθ G.N (TorusRefl.mirrorPairs H) (MirrorBs.bsT H)) (lin2 X Y A B))) N = _ :=
    zng_quad G h hh H β X Y A B (LatLim.sθL G.N H) N
  rw [zq]

include hh in
/-- m_b = m_a for the mirror b of a -/
theorem m_refl (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hB : 0 < 2 * G.N * G.N) (K : Nat) (β : Q)
    (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a b : Nat) (ha : a < K + 1) (e : a + b + 1 = 2 * K + 2) :
    ZNG G h (K + 1) β (wT G.N (K + 1) b c1 c2 c3 ν d1 d2 d3) N = ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N := by
  have tA := sθ_wT G.N (K + 1) a b ha e c1 c2 c3 d1 d2 d3 ν h1 h2 h3 k1 k2 k3 hν0 hν
  have vA : VarsIn (PL G.N (K + 1)) (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) :=
    vars_scale _ _ [] (fun _ hu => nomatch hu) _ (vars_Tq G.N (K + 1) a c1 c2 c3 ν d1 d2 d3 ha h1 h2 h3 k1 k2 k3 hν0 hν)
  rw [← zng_peq G h hh _ β _ _ tA N]
  exact ThetaAgree.zng_reflL G h hh hgrp hOX (K + 1) hB β _ vA N

include hh in
/-- **the centred plaquette reflection form**: FormErr Γ(a, b) Γ(a, b′) Γ(a′, b′) ((p_z + μ)² T_N) -/
theorem cen_formErr (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a a' b b' k : Nat) (ha' : a' < K + 1) (hk : a + k = a') (e : a + b + 1 = 2 * K + 2) (e' : a' + b' + 1 = 2 * K + 2)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N) μ)
    (hm1' : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3) N))
    (hm2' : ratO.le (ZNG G h (K + 1) β (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3) N) μ) :
    CSErrQ.FormErr
      (gam (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N)
        (ZNG G h (K + 1) β (wT G.N (K + 1) b c1 c2 c3 ν d1 d2 d3) N)
        (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b c1 c2 c3 ν d1 d2 d3)) N))
      (gam (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N)
        (ZNG G h (K + 1) β (wT G.N (K + 1) b' c1 c2 c3 ν d1 d2 d3) N)
        (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b' c1 c2 c3 ν d1 d2 d3)) N))
      (gam (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3) N)
        (ZNG G h (K + 1) β (wT G.N (K + 1) b' c1 c2 c3 ν d1 d2 d3) N)
        (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b' c1 c2 c3 ν d1 d2 d3)) N))
      (ratR.mul (ratR.mul (ratR.add pz μ) (ratR.add pz μ)) (LatLimU.TN (K + 1) β N)) := by
  intro x y px py hpx hpy ex ey
  have ha : a < K + 1 := Nat.lt_of_le_of_lt (hk ▸ Nat.le_add_right a k) ha'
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
  have vA : VarsIn (PL G.N (K + 1)) (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) :=
    vars_scale _ _ [] (fun _ hu => nomatch hu) _ (vars_Tq G.N (K + 1) a c1 c2 c3 ν d1 d2 d3 ha h1 h2 h3 k1 k2 k3 hν0 hν)
  have vB : VarsIn (PL G.N (K + 1)) (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3) :=
    vars_scale _ _ [] (fun _ hu => nomatch hu) _ (vars_Tq G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3 ha' h1 h2 h3 k1 k2 k3 hν0 hν)
  have bA := bd_wT G h hh (K + 1) a c1 c2 c3 ν d1 d2 d3 hN ha2 h1 h2 h3 k1 k2 k3 hν
  have bB := bd_wT G h hh (K + 1) a' c1 c2 c3 ν d1 d2 d3 hN ha2' h1 h2 h3 k1 k2 k3 hν
  have bb := bd_wT G h hh (K + 1) b c1 c2 c3 ν d1 d2 d3 hN hb h1 h2 h3 k1 k2 k3 hν
  have bb' := bd_wT G h hh (K + 1) b' c1 c2 c3 ν d1 d2 d3 hN hb' h1 h2 h3 k1 k2 k3 hν
  have tA := sθ_wT G.N (K + 1) a b ha e c1 c2 c3 d1 d2 d3 ν h1 h2 h3 k1 k2 k3 hν0 hν
  have tB := sθ_wT G.N (K + 1) a' b' ha' e' c1 c2 c3 d1 d2 d3 ν h1 h2 h3 k1 k2 k3 hν0 hν
  -- the coefficients X = z x, Y = z y, V = −(x m_a + y m_a′)
  generalize ez' : ZNG G h (K + 1) β (mpC oneQ) N = z at ez
  generalize ema : ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N = ma at hm1 hm2
  generalize ema' : ZNG G h (K + 1) β (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3) N = ma' at hm1' hm2'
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
      (lin2 (ratR.mul z x) (ratR.mul z y) (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3))
      (mpC oneQ)) :=
    vars_lin2 _ _ _ _ _ (vars_lin2 _ _ _ _ _ vA vB) (vars_C _ oneQ)
  have rp := LatLimU.rp_wilsonU G h hh hgrp hOX hN (K + 1) β hβ _ hF _ hC N
  rw [zng_cen2 G h hh hgrp hOX (K + 1) hB β _ _ vA vB, ema, ema', ez'] at rp
  have zA : ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3)
      (subst (LatLim.sθL G.N (K + 1)) (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3))) N =
      ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b c1 c2 c3 ν d1 d2 d3)) N :=
    zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tA) N
  have zAB : ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3)
      (subst (LatLim.sθL G.N (K + 1)) (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3))) N =
      ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b' c1 c2 c3 ν d1 d2 d3)) N :=
    zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tB) N
  have zBA : ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3)
      (subst (LatLim.sθL G.N (K + 1)) (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3))) N =
      ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b' c1 c2 c3 ν d1 d2 d3)) N := by
    rw [zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tA) N]
    exact (zng_ww_sym G h hh hgrp hOX K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν a a' b b' k hk e e').symm
  have zB : ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3)
      (subst (LatLim.sθL G.N (K + 1)) (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3))) N =
      ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b' c1 c2 c3 ν d1 d2 d3)) N :=
    zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tB) N
  rw [zA, zAB, zBA, zB] at rp
  have mb := m_refl G h hh hgrp hOX hB K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν a b ha e
  have mb' := m_refl G h hh hgrp hOX hB K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν a' b' ha' e'
  rw [ema] at mb
  rw [ema'] at mb'
  rw [mb, mb']
  try rw [ez']
  try rw [ema]
  try rw [ema']
  unfold ApproxCS.qf gam
  generalize ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b c1 c2 c3 ν d1 d2 d3)) N = p
    at rp ⊢
  generalize ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b' c1 c2 c3 ν d1 d2 d3)) N = q
    at rp ⊢
  generalize ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b' c1 c2 c3 ν d1 d2 d3)) N = r
    at rp ⊢
  generalize LatLimU.TN (K + 1) β N = T at rp ⊢
  exact nn_of_eq (by unfold sub; trace_state; q_ring) rp

end

end CSCen

#print axioms CSCen.sgn_mul
#print axioms CSCen.mul_bnd
#print axioms CSCen.peq_one
#print axioms CSCen.bd_cst
#print axioms CSCen.bd_cen
#print axioms CSCen.zng_cen2
#print axioms CSCen.m_refl
#print axioms CSCen.cen_formErr
