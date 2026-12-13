/-
  ym/CSPlaq — T45C-g5 step c6: the Cauchy–Schwarz inequality of the reflection pairing for time-like plaquettes at a
  fixed truncation order N (every gauge group G with a Haar integral, periodic box H = K + 1).  With the scaled
  plaquettes w_t = (1/N) Re tr U_p at lower base times a ≤ a′ < H (a + k = a′) and their mirrors b, b′
  (a + b + 1 = 2H), p = Z_N(w_a · w_b), q = Z_N(w_a · w_{b′}), r = Z_N(w_{a′} · w_{b′}):
      x² p + 2xy q + y² r ≥ −(|x| + |y|)² · T_N   (every rational x, y),
  with the observable-independent truncation error T_N of ym/LatLimU.
    wT, bd_wT        the scaled plaquette and |w_t| ≤ 1 (certified)
    sθ_wT            w_a[θ] ≡ w_b
    bd_lin           |x w + y w′| ≤ |x| + |y|
    zng_ww_sym       Z_N(w_a · w_{b′}) = Z_N(w_{a′} · w_b)
    form_plaq        x²p + xy(2q) + y²r ≥ −(|x| + |y|)² T_N for every x, y (so the limit form is nonnegative)
    small_of_err     the error term below −M δ for all large N
  Lean 4 core only, no axioms.
-/
import ym.QForm
import ym.PlaqCorr
import ym.LatLimU
import ym.BdSign
import ym.CSGap
import ym.HaarGenS

namespace CSPlaq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP WSplit TorusSh TorusRefl LatPlaq Open.YangMillsC.RatORing
  PlaqShift QForm LatVars ThetaDep

/-- the scaled time-like plaquette (1/N) Re tr U_p -/
def wT (N H t c1 c2 c3 ν d1 d2 d3 : Nat) : MP := mpScale (kW N) [] (Tq N H t c1 c2 c3 ν d1 d2 d3)

theorem idx_n (H t c1 c2 c3 μ : Nat) (ht : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (hμ : μ < 4) : idxL H t c1 c2 c3 μ < nLinks H := by
  rw [LatSides.nLinks_eq]; exact idx_lt_n H t c1 c2 c3 μ ht h1 h2 h3 hμ

/-- the wrapped observable x A + y B with both coefficient signs -/
theorem sθ_scale (s : Nat → MP) (k : Q) (P : MP) : PEq (subst s (mpScale k [] P)) (mpScale k [] (subst s P)) :=
  fun ρ => by rw [evP_subst, ev_scale, ev_scale, evP_subst]

theorem sθ_wT (N H a b : Nat) (ha : a < H) (e : a + b + 1 = 2 * H) (c1 c2 c3 d1 d2 d3 ν : Nat) (h1 : c1 < 2 * H)
    (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (k1 : d1 < 2 * H) (k2 : d2 < 2 * H) (k3 : d3 < 2 * H) (hν0 : ν ≠ 0)
    (hν : ν < 4) :
    PEq (subst (LatLim.sθL N H) (wT N H a c1 c2 c3 ν d1 d2 d3)) (wT N H b c1 c2 c3 ν d1 d2 d3) := fun ρ => by
  unfold wT
  rw [sθ_scale _ _ _ ρ, ev_scale, ev_scale, sθ_Tq N H a b ha e c1 c2 c3 d1 d2 d3 ν h1 h2 h3 k1 k2 k3 hν0 hν ρ]

theorem peq_lin2 (s : Nat → MP) (x y : Q) (A B A' B' : MP) (hA : PEq (subst s A) A') (hB : PEq (subst s B) B') :
    PEq (subst s (lin2 x y A B)) (lin2 x y A' B') := fun ρ => by
  unfold lin2
  rw [evP_subst, evP_add, evP_mul, evP_mul, evP_C, evP_C, ← evP_subst, ← evP_subst, hA ρ, hB ρ, evP_add, evP_mul,
    evP_mul, evP_C, evP_C]

theorem vars_C (P : Nat → Prop) (c : Q) : VarsIn P (mpC c) := fun t ht u hu => by
  change t ∈ [(c, ([] : List Nat))] at ht
  cases ht with
  | head => exact nomatch hu
  | tail _ h => exact nomatch h

theorem vars_lin2 (P : Nat → Prop) (x y : Q) (A B : MP) (hA : VarsIn P A) (hB : VarsIn P B) :
    VarsIn P (lin2 x y A B) :=
  vars_app P _ _ (vars_mul P _ _ (vars_C P x) hA) (vars_mul P _ _ (vars_C P y) hB)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem bd_wT (H t c1 c2 c3 ν d1 d2 d3 : Nat) (hN : 0 < G.N) (ht : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H)
    (h3 : c3 < 2 * H) (k1 : d1 < 2 * H) (k2 : d2 < 2 * H) (k3 : d3 < 2 * H) (hν : ν < 4) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one (wT G.N H t c1 c2 c3 ν d1 d2 d3) :=
  LatBd.bd_plaq G h hh H hN _ _ _ _ (idx_n H t c1 c2 c3 0 ht h1 h2 h3 (Nat.succ_pos 3))
    (idx_n H (nxt H t) c1 c2 c3 ν (nxt_lt H t ht) h1 h2 h3 hν) (idx_n H t d1 d2 d3 0 ht k1 k2 k3 (Nat.succ_pos 3))
    (idx_n H t c1 c2 c3 ν ht h1 h2 h3 hν)

include hh in
theorem bd_lin (H : Nat) (x y px py : Q) (hpx : ratO.le ratR.zero px) (hpy : ratO.le ratR.zero py)
    (ex : x = px ∨ x = ratR.neg px) (ey : y = py ∨ y = ratR.neg py) (A B : MP)
    (hA : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one A)
    (hB : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one B) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (ratR.add px py) (lin2 x y A B) := by
  have b := BoundE.bd_add ratR ratO _ _ _ _ _ (BdSign.bd_scaleS ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) x px ratR.one A hpx ex hA)
    (BdSign.bd_scaleS ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) y py ratR.one B hpy ey hB)
  rw [show ratR.add (ratR.mul px ratR.one) (ratR.mul py ratR.one) = ratR.add px py by lib_ring] at b
  exact b

include hh in
/-- the symmetry of the plaquette pairing, for the scaled plaquettes -/
theorem zng_ww_sym (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (N : Nat)
    (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν : ν < 4)
    (a1 a2 b1 b2 k : Nat) (hk : a1 + k = a2) (e1 : a1 + b1 + 1 = 2 * K + 2) (e2 : a2 + b2 + 1 = 2 * K + 2) :
    ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a1 c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b2 c1 c2 c3 ν d1 d2 d3)) N =
      ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a2 c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b1 c1 c2 c3 ν d1 d2 d3)) N := by
  have pw : ∀ s t, PEq (mpMul (wT G.N (K + 1) s c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) t c1 c2 c3 ν d1 d2 d3))
      (mpMul (mpC (ratR.mul (kW G.N) (kW G.N))) (PlaqCorr.TT G.N (K + 1) s t c1 c2 c3 ν d1 d2 d3)) := fun s t ρ => by
    unfold wT PlaqCorr.TT
    rw [evP_mul, evP_mul, evP_mul, evP_C, ev_scale, ev_scale]
    generalize evP ρ (Tq G.N (K + 1) s c1 c2 c3 ν d1 d2 d3) = u
    generalize evP ρ (Tq G.N (K + 1) t c1 c2 c3 ν d1 d2 d3) = v
    generalize kW G.N = w
    q_ring
  rw [zng_peq G h hh _ β _ _ (pw a1 b2) N, zng_peq G h hh _ β _ _ (pw a2 b1) N, ZLin.zng_smul G h hh,
    ZLin.zng_smul G h hh, PlaqCorr.zng_sym G h hh hgrp hOX K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν
      a1 a2 b1 b2 k hk e1 e2]

/-- the truncation error of ym/LatLimU becomes small: from the error bound at every order N, a uniform bound M of
  the squared coefficient sum gives  v_N ≥ −M δ  for all large N -/
theorem small_of_err (H : Nat) (β : Q) (hβ : ratPos.nn β) (v S : Nat → Q) (M δ : Q)
    (herr : ∀ N, ratO.le (ratR.neg (ratR.mul (ratR.mul (S N) (S N)) (LatLimU.TN H β N))) (v N))
    (hM : ∀ N, ratO.le (ratR.mul (S N) (S N)) M) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N0, ∀ j, ratO.le (ratR.neg (ratR.mul M δ)) (v (N0 + j)) := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  have hb : ratO.le ratR.zero (ratR.mul β (LatBd.bA H)) := by
    have s := ExpProdTail.mul_le_l ratR ratO β hβ' (LatBd.bA_nn H)
    rw [show ratR.mul β ratR.zero = ratR.zero by generalize β = x; lib_ring] at s
    exact s
  have hbP : ratPos.nn (ratR.mul β (LatBd.bA H)) := nn_of_eq (by unfold sub; lib_ring) hb
  obtain ⟨N0, hN0⟩ := TruncErr.T_small (ratR.mul β (LatBd.bA H)) δ hbP hδ hδ0 1
  refine ⟨N0, fun j => ?_⟩
  have hT : ratPos.nn (sub ratR δ (LatLimU.TN H β (N0 + j))) := hN0 j
  have hS : ratPos.nn (sub ratR M (ratR.mul (S (N0 + j)) (S (N0 + j)))) := hM (N0 + j)
  have h1 := herr (N0 + j)
  have h2 : ratPos.nn (ratR.mul (ratR.mul (S (N0 + j)) (S (N0 + j))) (sub ratR δ (LatLimU.TN H β (N0 + j)))) :=
    ratPos.nn_mul _ _ (nn_of_eq (by unfold sub; lib_ring) (HaarGenS.sq_nn (S (N0 + j)))) hT
  have h3 : ratPos.nn (ratR.mul (sub ratR M (ratR.mul (S (N0 + j)) (S (N0 + j)))) δ) := ratPos.nn_mul _ _ hS hδ
  have h4 := ratPos.nn_add _ _ (ratPos.nn_add _ _ h1 h2) h3
  generalize v (N0 + j) = w at h4 ⊢
  generalize S (N0 + j) = s at h4
  generalize LatLimU.TN H β (N0 + j) = t at h4
  exact nn_of_eq (by unfold sub; lib_ring) h4

include hh in
/-- **the plaquette reflection form at a fixed truncation order**: x²p + xy(2q) + y²r ≥ −(|x| + |y|)² T_N -/
theorem form_plaq (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (β : Q)
    (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a a' b b' k : Nat) (ha' : a' < K + 1) (hk : a + k = a') (e : a + b + 1 = 2 * K + 2) (e' : a' + b' + 1 = 2 * K + 2)
    (p q r x y px py : Q)
    (hp : p = ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b c1 c2 c3 ν d1 d2 d3)) N)
    (hq : q = ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b' c1 c2 c3 ν d1 d2 d3)) N)
    (hr : r = ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) b' c1 c2 c3 ν d1 d2 d3)) N)
    (hpx : ratO.le ratR.zero px) (hpy : ratO.le ratR.zero py)
    (ex : x = px ∨ x = ratR.neg px) (ey : y = py ∨ y = ratR.neg py) :
    ratO.le (ratR.neg (ratR.mul (ratR.mul (ratR.add px py) (ratR.add px py)) (LatLimU.TN (K + 1) β N)))
      (ratR.add (ratR.add (ratR.mul (ratR.mul x x) p) (ratR.mul (ratR.mul x y) (ratR.add q q)))
        (ratR.mul (ratR.mul y y) r)) := by
  have ha : a < K + 1 := Nat.lt_of_le_of_lt (hk ▸ Nat.le_add_right a k) ha'
  have hb : b < 2 * (K + 1) := Nat.le.intro (show b + 1 + a = 2 * (K + 1) from
    (show b + 1 + a = a + b + 1 by lib_nat).trans e)
  have hb' : b' < 2 * (K + 1) := Nat.le.intro (show b' + 1 + a' = 2 * (K + 1) from
    (show b' + 1 + a' = a' + b' + 1 by lib_nat).trans e')
  have hK2 : K + 1 ≤ 2 * (K + 1) := Nat.le.intro (show K + 1 + (K + 1) = 2 * (K + 1) by lib_nat)
  have ha2 : a < 2 * (K + 1) := Nat.lt_of_lt_of_le ha hK2
  have ha2' : a' < 2 * (K + 1) := Nat.lt_of_lt_of_le ha' hK2
  let A := wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3
  let B := wT G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3
  let F := lin2 x y A B
  have vA : VarsIn (PL G.N (K + 1)) A :=
    vars_scale _ _ [] (fun _ hu => nomatch hu) _ (vars_Tq G.N (K + 1) a c1 c2 c3 ν d1 d2 d3 ha h1 h2 h3 k1 k2 k3 hν0 hν)
  have vB : VarsIn (PL G.N (K + 1)) B :=
    vars_scale _ _ [] (fun _ hu => nomatch hu) _ (vars_Tq G.N (K + 1) a' c1 c2 c3 ν d1 d2 d3 ha' h1 h2 h3 k1 k2 k3 hν0 hν)
  have hF : VarsIn (PL G.N (K + 1)) F := vars_lin2 _ _ _ _ _ vA vB
  have bA := bd_wT G h hh (K + 1) a c1 c2 c3 ν d1 d2 d3 hN ha2 h1 h2 h3 k1 k2 k3 hν
  have bB := bd_wT G h hh (K + 1) a' c1 c2 c3 ν d1 d2 d3 hN ha2' h1 h2 h3 k1 k2 k3 hν
  have bb := bd_wT G h hh (K + 1) b c1 c2 c3 ν d1 d2 d3 hN hb h1 h2 h3 k1 k2 k3 hν
  have bb' := bd_wT G h hh (K + 1) b' c1 c2 c3 ν d1 d2 d3 hN hb' h1 h2 h3 k1 k2 k3 hν
  have tA := sθ_wT G.N (K + 1) a b ha e c1 c2 c3 d1 d2 d3 ν h1 h2 h3 k1 k2 k3 hν0 hν
  have tB := sθ_wT G.N (K + 1) a' b' ha' e' c1 c2 c3 d1 d2 d3 ν h1 h2 h3 k1 k2 k3 hν0 hν
  have bF := bd_lin G h hh (K + 1) x y px py hpx hpy ex ey A B bA bB
  have bTF := LatBd.bd_ev G h hh (K + 1) _ _ _ (fun ρ => (peq_lin2 _ x y A B _ _ tA tB ρ).symm)
    (bd_lin G h hh (K + 1) x y px py hpx hpy ex ey _ _ bb bb')
  have hC := BoundE.bd_mul ratR ratO _ _ _ _ _ bF bTF
  have rp := LatLimU.rp_wilsonU G h hh hgrp hOX hN (K + 1) β hβ F hF _ hC N
  rw [zng_quad G h hh] at rp
  have zA : ZNG G h (K + 1) β (mpMul A (subst (LatLim.sθL G.N (K + 1)) A)) N = p := by
    rw [hp]; exact zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tA) N
  have zAB : ZNG G h (K + 1) β (mpMul A (subst (LatLim.sθL G.N (K + 1)) B)) N = q := by
    rw [hq]; exact zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tB) N
  have zBA : ZNG G h (K + 1) β (mpMul B (subst (LatLim.sθL G.N (K + 1)) A)) N = q := by
    rw [hq, zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tA) N]
    exact (zng_ww_sym G h hh hgrp hOX K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν a a' b b' k hk e e').symm
  have zB : ZNG G h (K + 1) β (mpMul B (subst (LatLim.sθL G.N (K + 1)) B)) N = r := by
    rw [hr]; exact zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tB) N
  rw [zA, zAB, zBA, zB] at rp
  exact rp

end

end CSPlaq

#print axioms CSPlaq.idx_n
#print axioms CSPlaq.sθ_scale
#print axioms CSPlaq.sθ_wT
#print axioms CSPlaq.peq_lin2
#print axioms CSPlaq.vars_C
#print axioms CSPlaq.vars_lin2
#print axioms CSPlaq.bd_wT
#print axioms CSPlaq.bd_lin
#print axioms CSPlaq.zng_ww_sym
#print axioms CSPlaq.small_of_err
#print axioms CSPlaq.form_plaq
