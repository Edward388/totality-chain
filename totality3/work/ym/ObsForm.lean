/-
  ym/ObsForm — T45C-g5 step g5-8: the reflection form of ym/CSPlaq.form_plaq for an abstract time-indexed
  observable O : Nat → MP (O t = the observable, or a linear combination of a family, at time t).  The plaquette
  proof used only four properties, here hypotheses:
    hV    O t has its variables in the lower half PL for t + w < K + 1 (w = the time width of the observable)
    hθ    the reflection sends O a to O b when a + b + 1 = 2K + 2 (a + w < K + 1)
    hB    |O t| ≤ 1 (certified) for t < 2K + 2
    hsym  Z(O a₁ · O b₂) = Z(O a₂ · O b₁) for a₁ + k = a₂ and mirrored b's (translation and reflection symmetry)
    hsh   Z(O s · O i) = Z(O (s + k) · O (i + k)) for s, i + k low/mirrored (used only away from the plane, so a
          family is never translated across it)
  and the conclusion is the same form x²p + xy(2q) + y²r ≥ −(|x| + |y|)² T_N, so with ym/ObsChain the whole
  Cauchy–Schwarz chain holds for every such O.
    form_obs     the statement
    obs_formErr  FormErr d(2k) d(k) d(0) T_N on the distance sequence (with translation invariance hsh), i.e. the
                 hypothesis hform of ym/ObsChain
  Lean 4 core only, no axioms.
-/
import ym.CSPlaq
import ym.CSErrQ

namespace ObsForm

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP WSplit TorusSh TorusRefl LatPlaq Open.YangMillsC.RatORing
  PlaqShift QForm LatVars ThetaDep CSPlaq

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the reflection form of an abstract time-indexed observable** -/
theorem form_obs (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (β : Q)
    (hβ : ratPos.nn β) (N : Nat) (O : Nat → MP) (w : Nat)
    (hV : ∀ t, t + w < K + 1 → VarsIn (PL G.N (K + 1)) (O t))
    (hθ : ∀ a b, a + w < K + 1 → a + b + 1 = 2 * K + 2 → PEq (subst (LatLim.sθL G.N (K + 1)) (O a)) (O b))
    (hB : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (hsym : ∀ a1 a2 b1 b2 k, a1 + k = a2 → a2 + w < K + 1 → a1 + b1 + 1 = 2 * K + 2 → a2 + b2 + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O a1) (O b2)) N = ZNG G h (K + 1) β (mpMul (O a2) (O b1)) N)
    (a a' b b' k : Nat) (ha'w : a' + w < K + 1) (hk : a + k = a') (e : a + b + 1 = 2 * K + 2) (e' : a' + b' + 1 = 2 * K + 2)
    (p q r x y px py : Q)
    (hp : p = ZNG G h (K + 1) β (mpMul (O a) (O b)) N)
    (hq : q = ZNG G h (K + 1) β (mpMul (O a) (O b')) N)
    (hr : r = ZNG G h (K + 1) β (mpMul (O a') (O b')) N)
    (hpx : ratO.le ratR.zero px) (hpy : ratO.le ratR.zero py)
    (ex : x = px ∨ x = ratR.neg px) (ey : y = py ∨ y = ratR.neg py) :
    ratO.le (ratR.neg (ratR.mul (ratR.mul (ratR.add px py) (ratR.add px py)) (LatLimU.TN (K + 1) β N)))
      (ratR.add (ratR.add (ratR.mul (ratR.mul x x) p) (ratR.mul (ratR.mul x y) (ratR.add q q)))
        (ratR.mul (ratR.mul y y) r)) := by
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
  let A := O a
  let B := O a'
  let F := lin2 x y A B
  have hF : VarsIn (PL G.N (K + 1)) F := vars_lin2 _ _ _ _ _ (hV a haw) (hV a' ha'w)
  have tA := hθ a b haw e
  have tB := hθ a' b' ha'w e'
  have bF := bd_lin G h hh (K + 1) x y px py hpx hpy ex ey A B (hB a ha2) (hB a' ha2')
  have bTF := LatBd.bd_ev G h hh (K + 1) _ _ _ (fun ρ => (peq_lin2 _ x y A B _ _ tA tB ρ).symm)
    (bd_lin G h hh (K + 1) x y px py hpx hpy ex ey _ _ (hB b hb) (hB b' hb'))
  have hC := BoundE.bd_mul ratR ratO _ _ _ _ _ bF bTF
  have rp := LatLimU.rp_wilsonU G h hh hgrp hOX hN (K + 1) β hβ F hF _ hC N
  rw [zng_quad G h hh] at rp
  have zA : ZNG G h (K + 1) β (mpMul A (subst (LatLim.sθL G.N (K + 1)) A)) N = p := by
    rw [hp]; exact zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tA) N
  have zAB : ZNG G h (K + 1) β (mpMul A (subst (LatLim.sθL G.N (K + 1)) B)) N = q := by
    rw [hq]; exact zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tB) N
  have zBA : ZNG G h (K + 1) β (mpMul B (subst (LatLim.sθL G.N (K + 1)) A)) N = q := by
    rw [hq, zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tA) N]
    exact (hsym a a' b b' k hk ha'w e e').symm
  have zB : ZNG G h (K + 1) β (mpMul B (subst (LatLim.sθL G.N (K + 1)) B)) N = r := by
    rw [hr]; exact zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ (fun _ => rfl) tB) N
  rw [zA, zAB, zBA, zB] at rp
  exact rp

include hh in
/-- **the form on the distance sequence of an abstract observable**: FormErr d(2k) d(k) d(0) T_N -/
theorem obs_formErr (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (β : Q)
    (hβ : ratPos.nn β) (N : Nat) (O : Nat → MP) (w : Nat)
    (hV : ∀ t, t + w < K + 1 → VarsIn (PL G.N (K + 1)) (O t))
    (hθ : ∀ a b, a + w < K + 1 → a + b + 1 = 2 * K + 2 → PEq (subst (LatLim.sθL G.N (K + 1)) (O a)) (O b))
    (hB : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (hsym : ∀ a1 a2 b1 b2 k, a1 + k = a2 → a2 + w < K + 1 → a1 + b1 + 1 = 2 * K + 2 → a2 + b2 + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O a1) (O b2)) N = ZNG G h (K + 1) β (mpMul (O a2) (O b1)) N)
    (hsh : ∀ s k j i, s + k + w < K + 1 → j + k + w < K + 1 → i + (j + k) + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O s) (O i)) N = ZNG G h (K + 1) β (mpMul (O (s + k)) (O (i + k))) N)
    (a k m : Nat) (ha : a + k + k + w < K + 1) (e : a + (m + k + k) + 1 = 2 * K + 2) :
    CSErrQ.FormErr (ZNG G h (K + 1) β (mpMul (O a) (O (m + k + k))) N) (ZNG G h (K + 1) β (mpMul (O a) (O (m + k))) N)
      (ZNG G h (K + 1) β (mpMul (O a) (O m)) N) (LatLimU.TN (K + 1) β N) := by
  intro x y px py hpx hpy ex ey
  have e' : a + k + (m + k) + 1 = 2 * K + 2 := (show a + k + (m + k) + 1 = a + (m + k + k) + 1 by lib_nat).trans e
  have hb : m + k + k < 2 * K + 2 :=
    Nat.le.intro (show m + k + k + 1 + a = 2 * K + 2 from (show m + k + k + 1 + a = a + (m + k + k) + 1 by lib_nat).trans e)
  have hmk : m + k < 2 * K + 2 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb
  have hakw : a + k + w < K + 1 := Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right (a + k) k) w) ha
  have em : m + (a + k + k) + 1 = 2 * K + 2 := (show m + (a + k + k) + 1 = a + (m + k + k) + 1 by lib_nat).trans e
  have sh := hsh a k (a + k) m hakw ha em
  have hpx' : ratO.le ratR.zero px := nn_of_eq (by unfold sub; lib_ring) hpx
  have hpy' : ratO.le ratR.zero py := nn_of_eq (by unfold sub; lib_ring) hpy
  exact form_obs G h hh hgrp hOX hN K β hβ N O w hV hθ hB hsym a (a + k) (m + k + k) (m + k) k hakw rfl e e' _ _ _ x y px py
    rfl rfl sh hpx' hpy' ex ey

end

end ObsForm

#print axioms ObsForm.form_obs
#print axioms ObsForm.obs_formErr
