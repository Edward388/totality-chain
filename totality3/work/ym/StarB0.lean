/-
  ym/StarB0 — T45C-g7c step 7a: conjugating the first link (U ↦ U*, the other links fixed) does not change the
  (n+1)-link Haar integral, for every Haar integral h of a gauge group G (HaarOK, IsGroup, equations in the first
  matrix).  Used with the block reversal (RevPart) for the reflection θ of time-like links.
    star0         the substitution X ↦ X* on the first matrix, every other variable fixed
    only_sm       each entry of X* is a polynomial in the first matrix
    spec_star0    the specialisation of F(X*, ·) at ρ is the specialisation of F at ρ, composed with X ↦ X*
    integN_star0  integN (n+1) (F(X*, ·)) = integN (n+1) F
  Lean 4 core only, no axioms.
-/
import ym.HaarStar
import ym.DupGenM

namespace StarB0

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI
  PlaqAlg MatEval

/-- X ↦ X* on the first matrix, the other variables fixed -/
def star0 (N v : Nat) : MP := cond (isX N v) (sMat N (cmStar (cmVar N 0)) v) (mpV v)

theorem only_sm (N v : Nat) : OnlyX N (sMat N (cmStar (cmVar N 0)) v) := by
  have hv : MPIdent.VarsLt (2 * N * N) (sMat N (cmStar (cmVar N 0)) v) :=
    HaarStar.vl_look N _ _ (fun i j hi hj =>
      ⟨MPIdent.vl_V (by rw [Nat.zero_add]; exact coord_lt0 N j i hj hi),
       PlaqUnit.vl_scale _ _ (MPIdent.vl_V (by rw [Nat.zero_add]; exact coord_lt1 N j i hj hi))⟩)
      v (pairs N) (fun q hq => SMatLook.mem_pairs_lt N q hq)
  exact fun t ht w hw => Nat.ble_eq_true_of_le (hv t ht w hw)

theorem mix_t (N : Nat) (σ ρ : Nat → Q) (v : Nat) (h : isX N v = true) : mix N σ ρ v = σ v := by
  unfold mix; rw [h]; rfl

theorem mix_f (N : Nat) (σ ρ : Nat → Q) (v : Nat) (h : isX N v = false) : mix N σ ρ v = ρ v := by
  unfold mix; rw [h]; rfl

theorem evMono_congr (ρ1 ρ2 : Nat → Q) (e : ∀ v, ρ1 v = ρ2 v) : ∀ m : List Nat, evMono ρ1 m = evMono ρ2 m
  | [] => rfl
  | v :: m => by
    show mulQ (ρ1 v) (evMono ρ1 m) = mulQ (ρ2 v) (evMono ρ2 m)
    rw [e v, evMono_congr ρ1 ρ2 e m]

theorem evP_congr (ρ1 ρ2 : Nat → Q) (e : ∀ v, ρ1 v = ρ2 v) : ∀ F : MP, evP ρ1 F = evP ρ2 F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (evMono ρ1 m)) (evP ρ1 r) = addQ (mulQ c (evMono ρ2 m)) (evP ρ2 r)
    rw [evMono_congr ρ1 ρ2 e m, evP_congr ρ1 ρ2 e r]

/-- **the specialisation commutes with X ↦ X*** -/
theorem spec_star0 (N : Nat) (ρ : Nat → Q) (F : MP) :
    PEq (specH N ρ (subst (star0 N) F)) (atM N (cmStar (cmVar N 0)) (specH N ρ F)) := fun σ => by
  rw [ev_specH, evP_subst]
  show _ = evP σ (subst (sMat N (cmStar (cmVar N 0))) (specH N ρ F))
  rw [evP_subst, ev_specH]
  refine evP_congr _ _ (fun v => ?_) F
  cases hv : isX N v with
  | true =>
    show evP (mix N σ ρ) (cond (isX N v) _ _) = _
    rw [hv]
    show evP (mix N σ ρ) (sMat N (cmStar (cmVar N 0)) v) = _
    rw [mix_t N _ ρ v hv]
    exact DupGenM.evP_only N _ _ (fun u hu => mix_t N σ ρ u hu) _ (only_sm N v)
  | false =>
    show evP (mix N σ ρ) (cond (isX N v) _ _) = _
    rw [hv]
    show evP (mix N σ ρ) (mpV v) = _
    rw [evP_V, mix_f N σ ρ v hv, mix_f N _ ρ v hv]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **conjugating the first link does not change the product Haar integral** -/
theorem integN_star0 (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (n : Nat) (F : MP) :
    integN G h (n + 1) (subst (star0 G.N) F) = integN G h (n + 1) F := by
  rw [integN_succ, integN_succ]
  refine integN_peq G h hh n _ _ (fun ρ => ?_)
  rw [ev_shiftP, ev_shiftP, ev_partHG G h hh, ev_partHG G h hh,
    hh.congr _ _ (specH_only _ _ _) (HaarStar.only_star G.N _) (spec_star0 G.N _ F)]
  exact HaarStar.haar_star G h hh hgrp hOX _ (specH_only _ _ _)

end

end StarB0

#print axioms StarB0.only_sm
#print axioms StarB0.mix_t
#print axioms StarB0.mix_f
#print axioms StarB0.evP_congr
#print axioms StarB0.spec_star0
#print axioms StarB0.integN_star0
