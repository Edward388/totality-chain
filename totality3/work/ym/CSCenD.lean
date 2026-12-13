/-
  ym/CSCenD — T45C-g5 step 6d(i), centred: the centred plaquette form of ym/CSCen on one distance sequence, its
  Cauchy–Schwarz chain and the gap step at a fixed truncation order N.  With z = Z_N(1), m_t = Z_N(w_t),
  c(s, t) = Z_N(w_s · w_t) and the centred correlation Γ_a(t) = z (z c(a, t) − m_a m_t):
    m_shift       m_{t+k} = m_t (time translation invariance of one plaquette)
    cen_formD     FormErr Γ_a(m+2k) Γ_a(m+k) Γ_a(m) ((p_z + μ)² T_N)    (a + k < H, a + (m+2k) + 1 = 2H)
    cen_cs_err    Γ_a(m+k)² ≤ (Γ_a(m+2k) + 2E)(Γ_a(m) + 2E)             (E ≥ (p_z + μ)² T_N, E > 0)
    cen_chain_cs  Aⱼ² ≤ C₀ Aⱼ₊₁ + δ with Aⱼ = Γ_a(b − 2ʲ) + 2E, C₀ = Γ_a(b) + 2E, δ = 4EM + 4E²
    c0_nn_cen     C₀ ≥ 0
    gap_cen       the gap step CSErr.gap_err for the centred chain: clustering A_{k+1} ≤ D r^{2^{k+1}} + δ,
                  margin r D ≤ 2^{k+1} e and A₀ ≥ r C₀ + e give e^{2^{k+1}} ≤ δ (W_{k+1} + B^{2^{k+1}−1})
  The centred correlation is the connected correlation of GapWilsonLim (times z), so the clustering hypothesis
  is the one the strong-coupling cluster bound provides.  Lean 4 core only, no axioms.
-/
import ym.CSCen
import ym.CSPlaqD
import ym.CSChainD
import ym.CSGapN

namespace CSCenD

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP WSplit
  TorusSh TorusRefl LatPlaq PlaqShift QForm LatVars ThetaDep CSPlaq CSGap TimeShift ZShift LinkIntegral Indep

/-- the centred correlation Γ_a(t) = z (z c(a, t) − m_a m_t) -/
def Gc (G : GG) (h : MP → Q) (K : Nat) (β : Q) (N c1 c2 c3 ν d1 d2 d3 a t : Nat) : Q :=
  CSCen.gam (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N)
    (ZNG G h (K + 1) β (wT G.N (K + 1) t c1 c2 c3 ν d1 d2 d3) N)
    (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) t c1 c2 c3 ν d1 d2 d3)) N)

/-- the centring error (p_z + μ)² T_N -/
def Ecen (K : Nat) (β : Q) (N : Nat) (pz μ : Q) : Q :=
  ratR.mul (ratR.mul (ratR.add pz μ) (ratR.add pz μ)) (LatLimU.TN (K + 1) β N)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- one time step of a single plaquette -/
theorem m_step (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (N : Nat)
    (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν : ν < 4) (t : Nat) (ht : t + 1 < 2 * K + 2) :
    ZNG G h (K + 1) β (wT G.N (K + 1) (t + 1) c1 c2 c3 ν d1 d2 d3) N =
      ZNG G h (K + 1) β (wT G.N (K + 1) t c1 c2 c3 ν d1 d2 d3) N := by
  obtain ⟨ilt, _, _⟩ := rho_all (2 * K + 1)
  have p : PEq (subst (sS G.N K) (wT G.N (K + 1) t c1 c2 c3 ν d1 d2 d3))
      (wT G.N (K + 1) (rho (2 * K + 1) t) c1 c2 c3 ν d1 d2 d3) := fun ρ => by
    unfold wT
    rw [sθ_scale _ _ _ ρ, ev_scale, ev_scale,
      sS_Tq G.N K t (Nat.lt_of_succ_lt ht) c1 c2 c3 d1 d2 d3 ν h1 h2 h3 k1 k2 k3 hν ρ]
  rw [ilt t (Nat.lt_of_succ_lt_succ ht)] at p
  rw [← zng_peq G h hh _ β _ _ p N, zng_shift G h hh hgrp hOX K β _ N]

include hh in
/-- **m_{t+k} = m_t** -/
theorem m_shift (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (N : Nat)
    (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν : ν < 4) (t : Nat) :
    ∀ k, t + k < 2 * K + 2 →
    ZNG G h (K + 1) β (wT G.N (K + 1) (t + k) c1 c2 c3 ν d1 d2 d3) N =
      ZNG G h (K + 1) β (wT G.N (K + 1) t c1 c2 c3 ν d1 d2 d3) N
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : t + k + 1 < 2 * K + 2 := hk
    rw [show t + (k + 1) = t + k + 1 from rfl,
      m_step G h hh hgrp hOX K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν (t + k) hk']
    exact m_shift hgrp hOX K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν t k (Nat.lt_of_succ_lt hk')

include hh in
/-- **the centred form on the distance sequence** -/
theorem cen_formD (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a k m : Nat) (ha : a + k < K + 1) (e : a + (m + k + k) + 1 = 2 * K + 2)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N) μ) :
    CSErrQ.FormErr (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (m + k + k)) (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (m + k))
      (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a m) (Ecen K β N pz μ) := by
  have e' : a + k + (m + k) + 1 = 2 * K + 2 := (show a + k + (m + k) + 1 = a + (m + k + k) + 1 by lib_nat).trans e
  have hb : m + k + k < 2 * K + 2 :=
    Nat.le.intro (show m + k + k + 1 + a = 2 * K + 2 from (show m + k + k + 1 + a = a + (m + k + k) + 1 by lib_nat).trans e)
  have hmk : m + k < 2 * K + 2 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb
  have hak : a + k < 2 * K + 2 := Nat.lt_of_lt_of_le ha (Nat.le.intro (show K + 1 + (K + 1) = 2 * K + 2 by lib_nat))
  have ma := m_shift G h hh hgrp hOX K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν a k hak
  have mm := m_shift G h hh hgrp hOX K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν m k hmk
  have cs := CSPlaqD.zng_ww_shift G h hh hgrp hOX K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν a m k hak hmk
  have hm1' : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (wT G.N (K + 1) (a + k) c1 c2 c3 ν d1 d2 d3) N) := by
    rw [ma]; exact hm1
  have hm2' : ratO.le (ZNG G h (K + 1) β (wT G.N (K + 1) (a + k) c1 c2 c3 ν d1 d2 d3) N) μ := by
    rw [ma]; exact hm2
  have f := CSCen.cen_formErr G h hh hgrp hOX hN hB K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν
    a (a + k) (m + k + k) (m + k) k ha rfl e e' pz μ hpz ez hm1 hm2 hm1' hm2'
  have r : CSCen.gam (ZNG G h (K + 1) β (mpC oneQ) N)
      (ZNG G h (K + 1) β (wT G.N (K + 1) (a + k) c1 c2 c3 ν d1 d2 d3) N)
      (ZNG G h (K + 1) β (wT G.N (K + 1) (m + k) c1 c2 c3 ν d1 d2 d3) N)
      (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) (a + k) c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) (m + k) c1 c2 c3 ν d1 d2 d3)) N) =
      Gc G h K β N c1 c2 c3 ν d1 d2 d3 a m := by
    unfold Gc
    rw [ma, mm, ← cs]
  rw [r] at f
  exact f

include hh in
/-- **centred Cauchy–Schwarz on the distance sequence** -/
theorem cen_cs_err (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a k m : Nat) (ha : a + k < K + 1) (e : a + (m + k + k) + 1 = 2 * K + 2)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N) μ)
    (E : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (Ecen K β N pz μ) E) :
    ratO.le (ratR.mul (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (m + k)) (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (m + k)))
      (ratR.mul (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (m + k + k)) (ratR.add E E))
        (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a m) (ratR.add E E))) :=
  CSErrQ.cs_err_form _ _ _ E hE hE0 (CSErrQ.formErr_mono _ _ _ _ _ hTE
    (cen_formD G h hh hgrp hOX hN hB K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν a k m ha e pz μ hpz ez
      hm1 hm2))

include hh in
/-- **the centred Cauchy–Schwarz chain**: Aⱼ² ≤ C₀ Aⱼ₊₁ + δ -/
theorem cen_chain_cs (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (u : Nat → Nat) (h0 : u 0 + 1 = b)
    (n : Nat) (hu : ∀ j, j < n → u (j + 1) + (ee j + 1) = u j)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N) μ)
    (E M : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (Ecen K β N pz μ) E)
    (hM : ∀ j, j < n → ratO.le (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (u j)) M)
    (j : Nat) (hjn : j < n) (hj : a + (ee j + 1) < K + 1) :
    ratO.le
      (ratR.mul (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (u j)) (ratR.add E E))
        (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (u j)) (ratR.add E E)))
      (ratR.add (ratR.mul (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a b) (ratR.add E E))
        (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (u (j + 1))) (ratR.add E E)))
        (CSGapN.dE E M)) := by
  have hb := CSChainD.u_mirror u b h0 n hu j (Nat.le_of_lt hjn)
  have e : a + (u (j + 1) + (ee j + 1) + (ee j + 1)) + 1 = 2 * K + 2 := by
    rw [hu j hjn, hb]; exact eab
  have cs := cen_cs_err G h hh hgrp hOX hN hB K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν
    a (ee j + 1) (u (j + 1)) hj e pz μ hpz ez hm1 hm2 E hE hE0 hTE
  rw [hu j hjn, hb] at cs
  exact CSChainD.shift_cs _ _ _ E M hE (hM j hjn) cs

include hh in
/-- C₀ = Γ_a(b) + 2E ≥ 0 -/
theorem c0_nn_cen (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a b : Nat) (ha : a < K + 1) (eab : a + b + 1 = 2 * K + 2)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N) μ)
    (E : Q) (hE : ratPos.nn E) (hTE : ratO.le (Ecen K β N pz μ) E) :
    ratO.le ratR.zero (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a b) (ratR.add E E)) := by
  have e : a + (b + 0 + 0) + 1 = 2 * K + 2 := eab
  have f := cen_formD G h hh hgrp hOX hN hB K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν
    a 0 b ha e pz μ hpz ez hm1 hm2
  have p : ratPos.nn (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a b) E) :=
    CSErrQ.p_lower _ _ _ _ (CSErrQ.formErr_mono _ _ _ _ _ hTE f)
  exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ p hE)

include hh in
/-- **the gap step for the centred plaquette chain at a fixed truncation order** -/
theorem gap_cen (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (h0 : tm 0 + 1 = b)
    (k : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + (ee j + 1) = tm j)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N) μ)
    (E M B r D e : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (Ecen K β N pz μ) E)
    (hM0 : ratO.le ratR.zero M)
    (hM : ∀ j, j < k + 1 → ratO.le (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm j)) M)
    (hj : ∀ j, j < k + 1 → a + (ee j + 1) < K + 1)
    (hC0B : ratO.le (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a b) (ratR.add E E)) B)
    (haB : ∀ j, j ≤ k + 1 → ratO.le (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm j)) (ratR.add E E)) B)
    (hδ1 : ratO.le (CSGapN.dE E M) ratR.one) (hr : ratO.le ratR.zero r) (he : ratO.le ratR.zero e)
    (hcl : ratO.le (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm (k + 1))) (ratR.add E E))
      (ratR.add (ratR.mul D (pwR ratR r (ee (k + 1) + 1))) (CSGapN.dE E M)))
    (hL : ratO.le (ratR.mul r D) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hc : ratO.le (ratR.add (ratR.mul r (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a b) (ratR.add E E))) e)
      (ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm 0)) (ratR.add E E))) :
    ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (CSGapN.dE E M) (ratR.add (CSErr.wErr ratR B (k + 1)) (pwR ratR B (ee (k + 1))))) := by
  have hone : ratO.le ratR.zero ratR.one := nn_of_eq (by unfold sub; lib_ring) (LibOF.nn_one ratR ratPos)
  have ha : a < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hj 0 (Nat.succ_pos k))
  have hC0 := c0_nn_cen G h hh hgrp hOX hN hB K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν a b ha eab
    pz μ hpz ez hm1 hm2 E hE hTE
  have hEq : ratO.le ratR.zero E := nn_of_eq (by unfold sub; lib_ring) hE
  have h4E : ratO.le ratR.zero (ratR.add (ratR.add E E) (ratR.add E E)) :=
    TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ hEq hEq) (TMZ.nn_add ratR ratO _ _ hEq hEq)
  have hδ : ratO.le ratR.zero (CSGapN.dE E M) :=
    TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h4E hM0) (ratO.mul_nonneg _ _ h4E hEq)
  have ha0 := ratO.le_trans _ _ _ (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hr hC0) he) hc
  exact CSErr.gap_err ratR ratO hone (fun j => ratR.add (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm j)) (ratR.add E E))
    _ B (CSGapN.dE E M) r D e k hC0 hC0B ha0 hδ hδ1 haB
    (fun j hjk => cen_chain_cs G h hh hgrp hOX hN hB K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν
      a b eab tm h0 (k + 1) htm pz μ hpz ez hm1 hm2 E M hE hE0 hTE hM j hjk (hj j hjk))
    hr he hcl hL hc

end

end CSCenD

#print axioms CSCenD.m_step
#print axioms CSCenD.m_shift
#print axioms CSCenD.cen_formD
#print axioms CSCenD.cen_cs_err
#print axioms CSCenD.cen_chain_cs
#print axioms CSCenD.c0_nn_cen
#print axioms CSCenD.gap_cen
