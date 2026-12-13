/-
  ym/ObsCenD — T45C-g5 step g5-8: ym/CSCenD (the centred form on one distance sequence, its Cauchy–Schwarz chain and
  the gap step at a fixed truncation order) for an abstract time-indexed observable O : Nat → MP with the hypotheses
  of ym/ObsForm (hV, hθ, hBd, hsym, hsh) and the translation invariance of the one-point values
      hZ :  Z_N(O t) = Z_N(O 0)   for t + w < K + 1.
  With Γ_a(t) = GcO a t = z (z c(a, t) − m_a m_t):
    GcO           the centred correlation
    cen_formD     FormErr Γ_a(m+2k) Γ_a(m+k) Γ_a(m) ((p_z + μ)² T_N)    (a + 2k + w < K + 1, a + (m+2k) + 1 = 2K + 2)
    cen_cs_err    Γ_a(m+k)² ≤ (Γ_a(m+2k) + 2E)(Γ_a(m) + 2E)
    u_mirrorT     the chain times b − st·2ʲ (step st ≥ 0; st = 1 is the unit chain)
    cen_chain_cs  Aⱼ² ≤ C₀ Aⱼ₊₁ + δ along b − st·2ʲ
    c0_nn_cen     C₀ ≥ 0
    gap_cen       the gap step CSErr.gap_err for the centred chain of O
  The chain runs along the times b − st·2ʲ (any step st; with r replaced by r^st the gap step gives the
  st-step bound Γ_a(b − st) ≤ r^st Γ_a(b) + e) and needs a + 2 st 2ʲ + w < K + 1 (the translated pair must stay below the plane), the only change from the
  plaquette case.  Lean 4 core only, no axioms.
-/
import ym.CSCenD
import ym.ObsCen

namespace ObsCenD

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP WSplit
  TorusSh TorusRefl LatPlaq PlaqShift QForm LatVars ThetaDep CSPlaq CSGap TimeShift ZShift LinkIntegral Indep

/-- the centred correlation Γ_a(t) = z (z c(a, t) − m_a m_t) of an abstract observable -/
def GcO (G : GG) (h : MP → Q) (K : Nat) (β : Q) (N : Nat) (O : Nat → MP) (a t : Nat) : Q :=
  CSCen.gam (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (O a) N) (ZNG G h (K + 1) β (O t) N)
    (ZNG G h (K + 1) β (mpMul (O a) (O t)) N)

/-- the chain times at step st: u j + st 2ʲ = b -/
theorem u_mirrorT (u : Nat → Nat) (b st : Nat) (h0 : u 0 + st = b) (n : Nat)
    (hu : ∀ j, j < n → u (j + 1) + st * (ee j + 1) = u j) :
    ∀ j, j ≤ n → u j + st * (ee j + 1) = b
  | 0, _ => by
    show u 0 + st * (0 + 1) = b
    rw [show st * (0 + 1) = st by lib_nat]; exact h0
  | j + 1, hj => by
    have ih := u_mirrorT u b st h0 n hu j (Nat.le_of_succ_le hj)
    have s := ee_succ j
    have e1 : u (j + 1) + st * (ee (j + 1) + 1) = u (j + 1) + st * (ee j + 1) + st * (ee j + 1) := by
      rw [s]; lib_nat
    rw [e1, hu j hj]
    exact ih

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the centred form on the distance sequence** -/
theorem cen_formD (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (O : Nat → MP) (w : Nat)
    (hV : ∀ t, t + w < K + 1 → VarsIn (PL G.N (K + 1)) (O t))
    (hθ : ∀ a b, a + w < K + 1 → a + b + 1 = 2 * K + 2 → PEq (subst (LatLim.sθL G.N (K + 1)) (O a)) (O b))
    (hBd : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (hsym : ∀ a1 a2 b1 b2 k, a1 + k = a2 → a2 + w < K + 1 → a1 + b1 + 1 = 2 * K + 2 → a2 + b2 + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O a1) (O b2)) N = ZNG G h (K + 1) β (mpMul (O a2) (O b1)) N)
    (hsh : ∀ s k j i, s + k + w < K + 1 → j + k + w < K + 1 → i + (j + k) + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O s) (O i)) N = ZNG G h (K + 1) β (mpMul (O (s + k)) (O (i + k))) N)
    (hZ : ∀ t, t + w < K + 1 → ZNG G h (K + 1) β (O t) N = ZNG G h (K + 1) β (O 0) N)
    (a k m : Nat) (ha : a + k + k + w < K + 1) (e : a + (m + k + k) + 1 = 2 * K + 2)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (O a) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (O a) N) μ) :
    CSErrQ.FormErr (GcO G h K β N O a (m + k + k)) (GcO G h K β N O a (m + k))
      (GcO G h K β N O a m) (CSCenD.Ecen K β N pz μ) := by
  have e' : a + k + (m + k) + 1 = 2 * K + 2 := (show a + k + (m + k) + 1 = a + (m + k + k) + 1 by lib_nat).trans e
  have hb : m + k + k < 2 * K + 2 :=
    Nat.le.intro (show m + k + k + 1 + a = 2 * K + 2 from (show m + k + k + 1 + a = a + (m + k + k) + 1 by lib_nat).trans e)
  have haw1 : a + k + w < K + 1 := Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right (a + k) k) w) ha
  have haw0 : a + w < K + 1 := Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right a k) w) haw1
  have e'' : a + k + k + m + 1 = 2 * K + 2 := (show a + k + k + m + 1 = a + (m + k + k) + 1 by lib_nat).trans e
  have e3 : m + (a + k + k) + 1 = 2 * K + 2 := (show m + (a + k + k) + 1 = a + (m + k + k) + 1 by lib_nat).trans e
  have ma : ZNG G h (K + 1) β (O (a + k)) N = ZNG G h (K + 1) β (O a) N := (hZ (a + k) haw1).trans (hZ a haw0).symm
  have mr1 := ObsCen.m_reflO G h hh hgrp hOX hB K β N (O (a + k)) (hV (a + k) haw1) (O (m + k)) (hθ (a + k) (m + k) haw1 e')
  have mr2 := ObsCen.m_reflO G h hh hgrp hOX hB K β N (O (a + k + k)) (hV (a + k + k) ha) (O m) (hθ (a + k + k) m ha e'')
  have mm : ZNG G h (K + 1) β (O (m + k)) N = ZNG G h (K + 1) β (O m) N :=
    mr1.trans ((hZ (a + k) haw1).trans ((hZ (a + k + k) ha).symm.trans mr2.symm))
  have cs := hsh a k (a + k) m haw1 ha e3
  have hm1' : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (O (a + k)) N) := by
    rw [ma]; exact hm1
  have hm2' : ratO.le (ZNG G h (K + 1) β (O (a + k)) N) μ := by
    rw [ma]; exact hm2
  have f := ObsCen.obs_cenErr G h hh hgrp hOX hN hB K β hβ N O w hV hθ hBd hsym
    a (a + k) (m + k + k) (m + k) k haw1 rfl e e' pz μ hpz ez hm1 hm2 hm1' hm2'
  have r : CSCen.gam (ZNG G h (K + 1) β (mpC oneQ) N)
      (ZNG G h (K + 1) β (O (a + k)) N)
      (ZNG G h (K + 1) β (O (m + k)) N)
      (ZNG G h (K + 1) β (mpMul (O (a + k)) (O (m + k))) N) =
      GcO G h K β N O a m := by
    unfold GcO
    rw [ma, mm, ← cs]
  rw [r] at f
  exact f

include hh in
/-- **centred Cauchy–Schwarz on the distance sequence** -/
theorem cen_cs_err (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (O : Nat → MP) (w : Nat)
    (hV : ∀ t, t + w < K + 1 → VarsIn (PL G.N (K + 1)) (O t))
    (hθ : ∀ a b, a + w < K + 1 → a + b + 1 = 2 * K + 2 → PEq (subst (LatLim.sθL G.N (K + 1)) (O a)) (O b))
    (hBd : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (hsym : ∀ a1 a2 b1 b2 k, a1 + k = a2 → a2 + w < K + 1 → a1 + b1 + 1 = 2 * K + 2 → a2 + b2 + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O a1) (O b2)) N = ZNG G h (K + 1) β (mpMul (O a2) (O b1)) N)
    (hsh : ∀ s k j i, s + k + w < K + 1 → j + k + w < K + 1 → i + (j + k) + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O s) (O i)) N = ZNG G h (K + 1) β (mpMul (O (s + k)) (O (i + k))) N)
    (hZ : ∀ t, t + w < K + 1 → ZNG G h (K + 1) β (O t) N = ZNG G h (K + 1) β (O 0) N)
    (a k m : Nat) (ha : a + k + k + w < K + 1) (e : a + (m + k + k) + 1 = 2 * K + 2)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (O a) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (O a) N) μ)
    (E : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (CSCenD.Ecen K β N pz μ) E) :
    ratO.le (ratR.mul (GcO G h K β N O a (m + k)) (GcO G h K β N O a (m + k)))
      (ratR.mul (ratR.add (GcO G h K β N O a (m + k + k)) (ratR.add E E))
        (ratR.add (GcO G h K β N O a m) (ratR.add E E))) :=
  CSErrQ.cs_err_form _ _ _ E hE hE0 (CSErrQ.formErr_mono _ _ _ _ _ hTE
    (cen_formD G h hh hgrp hOX hN hB K β hβ N O w hV hθ hBd hsym hsh hZ a k m ha e pz μ hpz ez
      hm1 hm2))

include hh in
/-- **the centred Cauchy–Schwarz chain**: Aⱼ² ≤ C₀ Aⱼ₊₁ + δ -/
theorem cen_chain_cs (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (O : Nat → MP) (w : Nat)
    (hV : ∀ t, t + w < K + 1 → VarsIn (PL G.N (K + 1)) (O t))
    (hθ : ∀ a b, a + w < K + 1 → a + b + 1 = 2 * K + 2 → PEq (subst (LatLim.sθL G.N (K + 1)) (O a)) (O b))
    (hBd : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (hsym : ∀ a1 a2 b1 b2 k, a1 + k = a2 → a2 + w < K + 1 → a1 + b1 + 1 = 2 * K + 2 → a2 + b2 + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O a1) (O b2)) N = ZNG G h (K + 1) β (mpMul (O a2) (O b1)) N)
    (hsh : ∀ s k j i, s + k + w < K + 1 → j + k + w < K + 1 → i + (j + k) + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O s) (O i)) N = ZNG G h (K + 1) β (mpMul (O (s + k)) (O (i + k))) N)
    (hZ : ∀ t, t + w < K + 1 → ZNG G h (K + 1) β (O t) N = ZNG G h (K + 1) β (O 0) N)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (u : Nat → Nat) (st : Nat) (h0 : u 0 + st = b)
    (n : Nat) (hu : ∀ j, j < n → u (j + 1) + st * (ee j + 1) = u j)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (O a) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (O a) N) μ)
    (E M : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (CSCenD.Ecen K β N pz μ) E)
    (hM : ∀ j, j < n → ratO.le (GcO G h K β N O a (u j)) M)
    (j : Nat) (hjn : j < n) (hj : a + st * (ee j + 1) + st * (ee j + 1) + w < K + 1) :
    ratO.le
      (ratR.mul (ratR.add (GcO G h K β N O a (u j)) (ratR.add E E))
        (ratR.add (GcO G h K β N O a (u j)) (ratR.add E E)))
      (ratR.add (ratR.mul (ratR.add (GcO G h K β N O a b) (ratR.add E E))
        (ratR.add (GcO G h K β N O a (u (j + 1))) (ratR.add E E)))
        (CSGapN.dE E M)) := by
  have hb := u_mirrorT u b st h0 n hu j (Nat.le_of_lt hjn)
  have e : a + (u (j + 1) + st * (ee j + 1) + st * (ee j + 1)) + 1 = 2 * K + 2 := by
    rw [hu j hjn, hb]; exact eab
  have cs := cen_cs_err G h hh hgrp hOX hN hB K β hβ N O w hV hθ hBd hsym hsh hZ
    a (st * (ee j + 1)) (u (j + 1)) hj e pz μ hpz ez hm1 hm2 E hE hE0 hTE
  rw [hu j hjn, hb] at cs
  exact CSChainD.shift_cs _ _ _ E M hE (hM j hjn) cs

include hh in
/-- C₀ = Γ_a(b) + 2E ≥ 0 -/
theorem c0_nn_cen (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (O : Nat → MP) (w : Nat)
    (hV : ∀ t, t + w < K + 1 → VarsIn (PL G.N (K + 1)) (O t))
    (hθ : ∀ a b, a + w < K + 1 → a + b + 1 = 2 * K + 2 → PEq (subst (LatLim.sθL G.N (K + 1)) (O a)) (O b))
    (hBd : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (hsym : ∀ a1 a2 b1 b2 k, a1 + k = a2 → a2 + w < K + 1 → a1 + b1 + 1 = 2 * K + 2 → a2 + b2 + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O a1) (O b2)) N = ZNG G h (K + 1) β (mpMul (O a2) (O b1)) N)
    (hsh : ∀ s k j i, s + k + w < K + 1 → j + k + w < K + 1 → i + (j + k) + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O s) (O i)) N = ZNG G h (K + 1) β (mpMul (O (s + k)) (O (i + k))) N)
    (hZ : ∀ t, t + w < K + 1 → ZNG G h (K + 1) β (O t) N = ZNG G h (K + 1) β (O 0) N)
    (a b : Nat) (ha : a + w < K + 1) (eab : a + b + 1 = 2 * K + 2)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (O a) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (O a) N) μ)
    (E : Q) (hE : ratPos.nn E) (hTE : ratO.le (CSCenD.Ecen K β N pz μ) E) :
    ratO.le ratR.zero (ratR.add (GcO G h K β N O a b) (ratR.add E E)) := by
  have e : a + (b + 0 + 0) + 1 = 2 * K + 2 := eab
  have f := cen_formD G h hh hgrp hOX hN hB K β hβ N O w hV hθ hBd hsym hsh hZ
    a 0 b ha e pz μ hpz ez hm1 hm2
  have p : ratPos.nn (ratR.add (GcO G h K β N O a b) E) :=
    CSErrQ.p_lower _ _ _ _ (CSErrQ.formErr_mono _ _ _ _ _ hTE f)
  exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ p hE)

include hh in
/-- **the gap step for the centred chain of an abstract observable at a fixed truncation order** -/
theorem gap_cen (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (O : Nat → MP) (w : Nat)
    (hV : ∀ t, t + w < K + 1 → VarsIn (PL G.N (K + 1)) (O t))
    (hθ : ∀ a b, a + w < K + 1 → a + b + 1 = 2 * K + 2 → PEq (subst (LatLim.sθL G.N (K + 1)) (O a)) (O b))
    (hBd : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (hsym : ∀ a1 a2 b1 b2 k, a1 + k = a2 → a2 + w < K + 1 → a1 + b1 + 1 = 2 * K + 2 → a2 + b2 + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O a1) (O b2)) N = ZNG G h (K + 1) β (mpMul (O a2) (O b1)) N)
    (hsh : ∀ s k j i, s + k + w < K + 1 → j + k + w < K + 1 → i + (j + k) + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O s) (O i)) N = ZNG G h (K + 1) β (mpMul (O (s + k)) (O (i + k))) N)
    (hZ : ∀ t, t + w < K + 1 → ZNG G h (K + 1) β (O t) N = ZNG G h (K + 1) β (O 0) N)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (st : Nat) (h0 : tm 0 + st = b)
    (k : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + st * (ee j + 1) = tm j)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (O a) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (O a) N) μ)
    (E M B r D e : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (CSCenD.Ecen K β N pz μ) E)
    (hM0 : ratO.le ratR.zero M)
    (hM : ∀ j, j < k + 1 → ratO.le (GcO G h K β N O a (tm j)) M)
    (hj : ∀ j, j < k + 1 → a + st * (ee j + 1) + st * (ee j + 1) + w < K + 1)
    (hC0B : ratO.le (ratR.add (GcO G h K β N O a b) (ratR.add E E)) B)
    (haB : ∀ j, j ≤ k + 1 → ratO.le (ratR.add (GcO G h K β N O a (tm j)) (ratR.add E E)) B)
    (hδ1 : ratO.le (CSGapN.dE E M) ratR.one) (hr : ratO.le ratR.zero r) (he : ratO.le ratR.zero e)
    (hcl : ratO.le (ratR.add (GcO G h K β N O a (tm (k + 1))) (ratR.add E E))
      (ratR.add (ratR.mul D (pwR ratR r (ee (k + 1) + 1))) (CSGapN.dE E M)))
    (hL : ratO.le (ratR.mul r D) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hc : ratO.le (ratR.add (ratR.mul r (ratR.add (GcO G h K β N O a b) (ratR.add E E))) e)
      (ratR.add (GcO G h K β N O a (tm 0)) (ratR.add E E))) :
    ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (CSGapN.dE E M) (ratR.add (CSErr.wErr ratR B (k + 1)) (pwR ratR B (ee (k + 1))))) := by
  have hone : ratO.le ratR.zero ratR.one := nn_of_eq (by unfold sub; lib_ring) (LibOF.nn_one ratR ratPos)
  have ha : a + w < K + 1 := Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right a (st * (ee 0 + 1))) (Nat.le_add_right _ (st * (ee 0 + 1)))) w)
    (hj 0 (Nat.succ_pos k))
  have hC0 := c0_nn_cen G h hh hgrp hOX hN hB K β hβ N O w hV hθ hBd hsym hsh hZ a b ha eab
    pz μ hpz ez hm1 hm2 E hE hTE
  have hEq : ratO.le ratR.zero E := nn_of_eq (by unfold sub; lib_ring) hE
  have h4E : ratO.le ratR.zero (ratR.add (ratR.add E E) (ratR.add E E)) :=
    TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ hEq hEq) (TMZ.nn_add ratR ratO _ _ hEq hEq)
  have hδ : ratO.le ratR.zero (CSGapN.dE E M) :=
    TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h4E hM0) (ratO.mul_nonneg _ _ h4E hEq)
  have ha0 := ratO.le_trans _ _ _ (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hr hC0) he) hc
  exact CSErr.gap_err ratR ratO hone (fun j => ratR.add (GcO G h K β N O a (tm j)) (ratR.add E E))
    _ B (CSGapN.dE E M) r D e k hC0 hC0B ha0 hδ hδ1 haB
    (fun j hjk => cen_chain_cs G h hh hgrp hOX hN hB K β hβ N O w hV hθ hBd hsym hsh hZ
      a b eab tm st h0 (k + 1) htm pz μ hpz ez hm1 hm2 E M hE hE0 hTE hM j hjk (hj j hjk))
    hr he hcl hL hc

end

end ObsCenD

#print axioms ObsCenD.u_mirrorT
#print axioms ObsCenD.cen_formD
#print axioms ObsCenD.cen_cs_err
#print axioms ObsCenD.cen_chain_cs
#print axioms ObsCenD.c0_nn_cen
#print axioms ObsCenD.gap_cen
