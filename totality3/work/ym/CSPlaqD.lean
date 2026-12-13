/-
  ym/CSPlaqD — T45C-g5 step 6d(i): the plaquette reflection form of ym/CSPlaq written on one distance sequence.
  Fix a lower base time a and a spatial plaquette position; for an upper time m put
      d(n) = Z_N(w_a · w_{m+n})     (w_t the scaled time-like plaquette (1/N) Re tr U_p at base time t).
  If a + k < H and a + (m + 2k) + 1 = 2H (so m + 2k is the mirror of a), then the three coefficients
      p = d(2k), q = d(k), r = Z_N(w_{a+k} · w_{m+k}) = d(0)
  satisfy the error form of ym/CSErrQ with error T_N (ym/LatLimU), hence
      d(k)² ≤ (d(2k) + 2E)(d(0) + 2E)      for every E ≥ T_N, E > 0.
    zng_ww_shift   Z_N(w_s · w_t) = Z_N(w_{s+k} · w_{t+k})   (s + k, t + k < 2H)
    plaq_formErr   FormErr d(2k) d(k) d(0) T_N
    plaq_cs_err    d(k)² ≤ (d(2k) + 2E)(d(0) + 2E)
  Lean 4 core only, no axioms.
-/
import ym.CSPlaq
import ym.CSErrQ

namespace CSPlaqD

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP WSplit TorusSh TorusRefl LatPlaq Open.YangMillsC.RatORing
  PlaqShift QForm LatVars ThetaDep CSPlaq

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- translation invariance of the scaled plaquette correlation -/
theorem zng_ww_shift (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (N : Nat)
    (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν : ν < 4)
    (s t k : Nat) (hs : s + k < 2 * K + 2) (ht : t + k < 2 * K + 2) :
    ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) s c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) t c1 c2 c3 ν d1 d2 d3)) N =
      ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) (s + k) c1 c2 c3 ν d1 d2 d3)
        (wT G.N (K + 1) (t + k) c1 c2 c3 ν d1 d2 d3)) N := by
  have pw : ∀ s t, PEq (mpMul (wT G.N (K + 1) s c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) t c1 c2 c3 ν d1 d2 d3))
      (mpMul (mpC (ratR.mul (kW G.N) (kW G.N))) (PlaqCorr.TT G.N (K + 1) s t c1 c2 c3 ν d1 d2 d3)) := fun s t ρ => by
    unfold wT PlaqCorr.TT
    rw [evP_mul, evP_mul, evP_mul, evP_C, ev_scale, ev_scale]
    generalize evP ρ (Tq G.N (K + 1) s c1 c2 c3 ν d1 d2 d3) = u
    generalize evP ρ (Tq G.N (K + 1) t c1 c2 c3 ν d1 d2 d3) = v
    generalize kW G.N = w
    q_ring
  rw [zng_peq G h hh _ β _ _ (pw s t) N, zng_peq G h hh _ β _ _ (pw (s + k) (t + k)) N, ZLin.zng_smul G h hh,
    ZLin.zng_smul G h hh, PlaqCorr.zng_k G h hh hgrp hOX K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν s t k hs ht]

include hh in
/-- **the plaquette form on the distance sequence**: FormErr d(2k) d(k) d(0) T_N -/
theorem plaq_formErr (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (β : Q)
    (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a k m : Nat) (ha : a + k < K + 1) (e : a + (m + k + k) + 1 = 2 * K + 2) :
    CSErrQ.FormErr
      (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) (m + k + k) c1 c2 c3 ν d1 d2 d3)) N)
      (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) (m + k) c1 c2 c3 ν d1 d2 d3)) N)
      (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) m c1 c2 c3 ν d1 d2 d3)) N)
      (LatLimU.TN (K + 1) β N) := by
  intro x y px py hpx hpy ex ey
  have e' : a + k + (m + k) + 1 = 2 * K + 2 := (show a + k + (m + k) + 1 = a + (m + k + k) + 1 by lib_nat).trans e
  have hb : m + k + k < 2 * K + 2 :=
    Nat.le.intro (show m + k + k + 1 + a = 2 * K + 2 from (show m + k + k + 1 + a = a + (m + k + k) + 1 by lib_nat).trans e)
  have hmk : m + k < 2 * K + 2 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb
  have hak : a + k < 2 * K + 2 := Nat.lt_of_lt_of_le ha (Nat.le.intro (show K + 1 + (K + 1) = 2 * K + 2 by lib_nat))
  have sh := zng_ww_shift G h hh hgrp hOX K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν a m k hak hmk
  have hpx' : ratO.le ratR.zero px := nn_of_eq (by unfold sub; lib_ring) hpx
  have hpy' : ratO.le ratR.zero py := nn_of_eq (by unfold sub; lib_ring) hpy
  have f := form_plaq G h hh hgrp hOX hN K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν
    a (a + k) (m + k + k) (m + k) k ha rfl e e' _ _ _ x y px py rfl rfl sh hpx' hpy' ex ey
  exact f

include hh in
/-- **Cauchy–Schwarz on the distance sequence**: d(k)² ≤ (d(2k) + 2E)(d(0) + 2E) for E ≥ T_N, E > 0 -/
theorem plaq_cs_err (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (β : Q)
    (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a k m : Nat) (ha : a + k < K + 1) (e : a + (m + k + k) + 1 = 2 * K + 2)
    (E : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (LatLimU.TN (K + 1) β N) E) :
    ratO.le
      (ratR.mul (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) (m + k) c1 c2 c3 ν d1 d2 d3)) N)
        (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) (m + k) c1 c2 c3 ν d1 d2 d3)) N))
      (ratR.mul
        (ratR.add (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3)
          (wT G.N (K + 1) (m + k + k) c1 c2 c3 ν d1 d2 d3)) N) (ratR.add E E))
        (ratR.add (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3)
          (wT G.N (K + 1) m c1 c2 c3 ν d1 d2 d3)) N) (ratR.add E E))) :=
  CSErrQ.cs_err_form _ _ _ E hE hE0 (CSErrQ.formErr_mono _ _ _ _ _ hTE
    (plaq_formErr G h hh hgrp hOX hN K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν a k m ha e))

end

end CSPlaqD

#print axioms CSPlaqD.zng_ww_shift
#print axioms CSPlaqD.plaq_formErr
#print axioms CSPlaqD.plaq_cs_err
