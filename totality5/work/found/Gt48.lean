/-
  T194 (classifying topos), part 48. found/Gt48 — in an inhabited sheaf
  model, every tuple x of [[A.φ]] has an image under an arrow θ : A → B
  (glued from the local images); this gives the natural transformation
  F_N(θ) : [[A.φ]] → [[B.φ]].

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt47

namespace Found

namespace Gt

open Sh

variable {T : Seq → Prop} (N : SModel T) (Kc : CP.Classical') (hI : Inh N)

include Kc hI in
theorem relT_ex {A B : SObj} {θ : GFm} (hθ : IsArr T A B θ) {c : N.D.Ob} (x : Tup N A.n c) (hx : SatT N A x) :
    ∃ y : Tup N B.n c, SatT N B y ∧ RelT N θ x y := by
  let S := WitT N (B := B) θ x
  let pick : {e : N.D.Ob} → (f : N.D.Hom e c) → S.S f → Tup N B.n e := fun f hf =>
    Kc.ch (fun y => SatT N B y ∧ RelT N θ (resT N f x) y) hf
  have pk : ∀ {e} (f : N.D.Hom e c) (hf : S.S f), SatT N B (pick f hf) ∧ RelT N θ (resT N f x) (pick f hf) :=
    fun f hf => Kc.ch_spec (fun y => SatT N B y ∧ RelT N θ (resT N f x) y) hf
  let m : MFam (FP N B) S :=
    ⟨fun f hf => ⟨pick f hf, (pk f hf).1⟩,
     fun {_} {f f'} hf hf' e => relT_uniq N hI hθ (pk f hf).2
       (relT_resp N θ (fun i h => (N.M.P.obj _).symm (N.M.P.map_resp (x i h) e)) (fun _ _ => (N.M.P.obj _).refl _)
         (pk f' hf').2),
     fun f hf g => relT_uniq N hI hθ (pk _ (S.stable hf g)).2
       (relT_resp N θ (fun i h => (N.M.P.obj _).symm (N.M.P.map_comp g f (x i h))) (fun _ _ => (N.M.P.obj _).refl _)
         (relT_res N θ g (pk f hf).2))⟩
  match (fp_sheaf N Kc B c S (witT_cov N hI hθ x hx) m).1 with
  | ⟨a, ha⟩ =>
  refine ⟨a.1, a.2, fun d f ρ => force_local N.K N.M N.closed θ _ (pullS f S) (N.K.pull f (witT_cov N hI hθ x hx))
    (fun e g hg => ?_)⟩
  have r := (pk (N.D.comp g f) hg).2 e (N.D.id e) (resV N.M g ρ)
  refine force_eqval N.K N.M (fun i => (res_tv N g _ (resT N f a.1) i).symm) θ ?_
  refine force_resp N.K N.M θ (tv_eqv N (fun i h => (N.M.P.obj e).trans (N.M.P.map_id e _)
      ((N.M.P.obj e).trans ((N.M.P.obj e).symm (ha e (N.D.comp g f) hg i h)) (N.M.P.map_comp g f (a.1 i h))))
    (fun j => ?_)) r
  rw [res_tv N g ρ (resT N f x) j]
  exact tv_eqv N (fun i h => (N.M.P.obj e).trans (N.M.P.map_id e _) (N.M.P.map_comp g f (x i h)))
    (fun _ => (N.M.P.obj e).refl _) j

/-- F_N on arrows -/
def FMap {A B : SObj} {θ : GFm} (hθ : IsArr T A B θ) : PNat (FP N A) (FP N B) where
  app _ x := ⟨Kc.ch (fun y => SatT N B y ∧ RelT N θ x.1 y) (relT_ex N Kc hI hθ x.1 x.2),
    (Kc.ch_spec (fun y => SatT N B y ∧ RelT N θ x.1 y) (relT_ex N Kc hI hθ x.1 x.2)).1⟩
  app_eqv c {x x'} h := relT_uniq N hI hθ
    (Kc.ch_spec (fun y => SatT N B y ∧ RelT N θ x.1 y) (relT_ex N Kc hI hθ x.1 x.2)).2
    (relT_resp N θ (fun i hi => (N.M.P.obj c).symm (h i hi)) (fun _ _ => (N.M.P.obj c).refl _)
      (Kc.ch_spec (fun y => SatT N B y ∧ RelT N θ x'.1 y) (relT_ex N Kc hI hθ x'.1 x'.2)).2)
  nat {_ _} f x := relT_uniq N hI hθ
    (Kc.ch_spec (fun y => SatT N B y ∧ RelT N θ (resT N f x.1) y) (relT_ex N Kc hI hθ _ ((FP N A).map f x).2)).2
    (relT_res N θ f (Kc.ch_spec (fun y => SatT N B y ∧ RelT N θ x.1 y) (relT_ex N Kc hI hθ x.1 x.2)).2)

theorem fmap_rel {A B : SObj} {θ : GFm} (hθ : IsArr T A B θ) {c : N.D.Ob} (x : ((FP N A).obj c).car) :
    RelT N θ x.1 ((FMap N Kc hI hθ).app c x).1 :=
  (Kc.ch_spec (fun y => SatT N B y ∧ RelT N θ x.1 y) (relT_ex N Kc hI hθ x.1 x.2)).2

end Gt

end Found

#print axioms Found.Gt.relT_ex
#print axioms Found.Gt.FMap
#print axioms Found.Gt.fmap_rel
