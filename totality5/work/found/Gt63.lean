/-
  T194 (classifying topos), part 63. found/Gt63 — for an inhabited sheaf
  model N, the model of the functor F_N is isomorphic to N: relations of
  N_{F_N} hold exactly when N's relations hold of the corresponding
  elements.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt62

namespace Found

namespace Gt

open Sh

theorem rangeG_allLt : (m : Nat) → AllLtG m (rangeG m)
  | 0 => trivial
  | m + 1 => ⟨Nat.lt_succ_self m, allLtG_mono (Nat.le_succ m) (rangeG m) (rangeG_allLt m)⟩

theorem leq_comm_map {C : ECat.{0, 0}} (P : Psh.{0, 0, 0} C) {c : C.Ob} {X Y : Type} (f : X → (P.obj c).car) (g : Y → X)
    (g' : Z → (P.obj c).car) (f' : Y → Z) (h : ∀ y, (P.obj c).eqv (f (g y)) (g' (f' y))) :
    (l : List Y) → LEq P c (lmapG f (lmapG g l)) (lmapG g' (lmapG f' l))
  | [] => trivial
  | y :: l => ⟨h y, leq_comm_map P f g g' f' h l⟩

variable {T : Seq → Prop} (N : SModel T) (Kc : CP.Classical') (hI : Inh N)

theorem rel_fwd_N (R : Nat) (c : N.D.Ob) (l : List (((FP N U1).obj c).car))
    (h : (NFStr T N.K (FN N Kc hI)).rel R c l) : N.M.rel R c (lmapG ((u1Fwd N).app c) l) := by
  refine N.closed.rel_loc R c _ _ h (fun d g ⟨m, E, ρ, e, _, h1, s⟩ => ?_)
  refine N.closed.rel_loc R d _ _ (hI d) (fun d' h' ⟨p, _⟩ => ?_)
  let σ := tv N (fun _ => p) (resT N h' e.1)
  let y : Nat → ((FP N U1).obj d).car := fun i => (FMap N Kc hI (ρ i).2).app d e
  let v : Nat → (N.M.P.obj d').car := fun i => N.M.P.map h' ((y i).1 0 Nat.zero_lt_one)
  have hv : ∀ i, i < m → force N.K N.M d' (extV N.M σ (v i)) (ρ i).1 := fun i _ =>
    force_eqval N.K N.M (ρ := tv N σ (resT N h' (y i).1)) (fun j => match j with
      | 0 => tv_lt N σ _ Nat.zero_lt_one
      | j + 1 => tv_ge N σ _ j) _ (fmap_rel N Kc hI (ρ i).2 e d' h' (fun _ => p))
  have q := s N d' σ v (e.2 d' h' (fun _ => p)) hv
  refine N.M.rel_resp R d' _ _ ?_ q
  have l1 := leq_lmap N.M.P h' _ _ (leq_app (u1Fwd N) _ _ h1)
  have e1 : lmapG (N.M.P.map h') (lmapG ((u1Fwd N).app d) (elsL T N.K (FN N Kc hI) ρ m e)) = lmapG v (rangeG m) := by
    show lmapG (N.M.P.map h') (lmapG ((u1Fwd N).app d) (lmapG y (rangeG m))) = lmapG v (rangeG m)
    rw [lmap_lmap, lmap_lmap]
    rfl
  rw [e1] at l1
  exact leq_trans N.M.P _ _ _ l1 (leq_lmap N.M.P h' _ _ (leq_comm_map N.M.P ((u1Fwd N).app d) (((FN N Kc hI).obj U1).1.map g) (N.M.P.map g) ((u1Fwd N).app c)
    (fun _ => (N.M.P.obj d).refl _) l))

theorem rel_bwd_N (R : Nat) (c : N.D.Ob) (l : List (N.M.P.obj c).car) (h : N.M.rel R c l) :
    (NFStr T N.K (FN N Kc hI)).rel R c (lmapG ((u1Bwd N).app c) l) := by
  let m := lenG l
  let φR : GFm := .atom R (rangeG m)
  have hφR : FVg (m + 1) φR := allLtG_mono (Nat.le_succ m) (rangeG m) (rangeG_allLt m)
  let E := ctxO m φR hφR
  let ρ := varV T m φR hφR
  refine cov_mono N.K (hI c) (fun d g ⟨p, _⟩ => ?_)
  let lg := lmapG (N.M.P.map g) l
  have hlg : lenG lg = m := len_lmapG _ l
  let et : Tup N E.n d := fun i _ => extLV N.M (fun _ => p) lg i
  have rng : lmapG (extLV N.M (fun _ => p) lg) (rangeG m) = lg := by
    have q := extLV_range N.M (fun _ => p) lg
    rw [hlg] at q
    exact q
  have sat : SatT N E et := fun d' f ρ' => by
    show N.M.rel R d' (lmapG (tv N ρ' (resT N f et)) (rangeG m))
    have e1 : lmapG (tv N ρ' (resT N f et)) (rangeG m) = lmapG (N.M.P.map f) (lmapG (extLV N.M (fun _ => p) lg) (rangeG m)) := by
      rw [lmap_lmap]
      exact lmapG_congr _ (fun i hi => tv_lt N ρ' _ (Nat.lt_succ_of_lt (mem_rangeG m i hi)))
    rw [e1, rng]
    exact N.M.rel_stable R f lg (N.M.rel_stable R g l h)
  let e : ((FP N E).obj d).car := ⟨et, sat⟩
  refine ⟨m, E, ρ, e, (len_lmapG _ l).symm, ?_, ?_⟩
  · have e3 : lmapG (fun i => (u1Bwd N).app d (extLV N.M (fun _ => p) lg i)) (rangeG m) = lmapG ((u1Bwd N).app d) lg := by
      rw [← lmap_lmap (extLV N.M (fun _ => p) lg) ((u1Bwd N).app d) (rangeG m), rng]
    refine leq_trans (FP N U1) _ (lmapG ((u1Bwd N).app d) lg) _ ?_
      (leq_comm_map (FP N U1) ((u1Bwd N).app d) (N.M.P.map g) (((FN N Kc hI).obj U1).1.map g) ((u1Bwd N).app c)
        (fun _ => ((FP N U1).obj d).refl _) l)
    rw [← e3]
    refine leq_of_mem (FP N U1) _ _ _ (fun i hi => ?_)
    have hi1 : i < m + 1 := Nat.lt_succ_of_lt (mem_rangeG m i hi)
    have hr : ρ i = varE T m φR hφR i hi1 := varV_lt T m φR hφR hi1
    show ((FP N U1).obj d).eqv ((FMap N Kc hI (ρ i).2).app d e) _
    rw [hr]
    exact relT_uniq N hI (varE T m φR hφR i hi1).2 (fmap_rel N Kc hI _ e)
      (relT_proj N E U1 i hi1 et sat _ (fun j hj => match j, hj with
        | 0, _ => by
          show (N.M.P.obj d).eqv (extLV N.M (fun _ => p) lg i) (extLV N.M (fun _ => p) lg (0 + i))
          rw [Nat.zero_add]
          exact (N.M.P.obj d).refl _
        | j + 1, hj => absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero j)))
  · intro N' c' σ v hE hv
    refine N'.M.rel_resp R c' _ _ (leq_of_mem N'.M.P _ _ _ (fun i hi => ?_)) hE
    have hi1 : i < m + 1 := Nat.lt_succ_of_lt (mem_rangeG m i hi)
    have f := hv i (mem_rangeG m i hi)
    rw [show ρ i = varE T m φR hφR i hi1 from varV_lt T m φR hφR hi1] at f
    have q := ((force_projF N'.K N'.M E 1 i σ [v i] rfl).1 f).2 0 Nat.zero_lt_one
    rw [Nat.zero_add] at q
    exact (N'.M.P.obj c').symm q

/-- the model of F_N is isomorphic to N -/
def nfn_iso : SIso (NFStr T N.K (FN N Kc hI)) N.M where
  fwd := u1Fwd N
  bwd := u1Bwd N
  fb := u1_fb N
  bf := fun _ _ => (N.M.P.obj _).refl _
  rel_fwd := rel_fwd_N N Kc hI
  rel_bwd := rel_bwd_N N Kc hI

end Gt

end Found

#print axioms Found.Gt.rangeG_allLt
#print axioms Found.Gt.rel_fwd_N
#print axioms Found.Gt.rel_bwd_N
#print axioms Found.Gt.nfn_iso
#print axioms Found.Gt.leq_comm_map
