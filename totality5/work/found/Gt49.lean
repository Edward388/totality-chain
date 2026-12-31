/-
  T194 (classifying topos), part 49. found/Gt49 — an inhabited sheaf model
  N of T gives a functor F_N : C_T → Sh(D, K), A ↦ [[A.φ]], θ ↦ F_N(θ):
  provably equal arrows go to equal maps, identities to identities,
  composites to composites.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt48

namespace Found

namespace Gt

open Sh

variable {T : Seq → Prop} (N : SModel T) (Kc : CP.Classical') (hI : Inh N)

theorem tv_tl {a b : Nat} {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car) (Y : Tup N a c) (Z : Tup N b c) :
    ∀ i, extLV N.M (extLV N.M σ (witL N.M (tv N σ Y) a)) (witL N.M (tv N σ Z) b) i = tv N (tv N σ Y) Z i := fun i => by
  rw [extLV_base N.M (tv_list N σ Y) _ i]
  match Nat.decLt i b with
  | isTrue h => rw [witL_val N.M _ b _ i h, tv_lt N σ Z h, tv_lt N _ Z h]
  | isFalse h => match not_lt_split h with
    | ⟨j, e⟩ =>
      subst e
      rw [shift_val N.M _ _ b (len_witL N.M _ b) j, tv_ge]

theorem arreq_rel {B : SObj} {θ θ' : GFm} (h : ArrEq T B θ θ') {a : Nat} {c : N.D.Ob} {x : Tup N a c}
    {y : Tup N B.n c} (r : RelT N θ x y) : RelT N θ' x y := fun d f ρ => by
  let β := tv N ρ (resT N f x)
  have f1 := force_eqval N.K N.M (fun j => (tv_list N β (resT N f y) j).symm) θ (r d f ρ)
  exact force_eqval N.K N.M (tv_list N β (resT N f y)) θ' ((h N d β _ (len_witL N.M _ B.n)).1 f1)

theorem id_rel (A : SObj) {c : N.D.Ob} (x : ((FP N A).obj c).car) : RelT N (idF A) x.1 x.1 := fun d f ρ => by
  let X := resT N f x.1
  refine ⟨(force_ren N.K N.M A.φ _ _).2 (force_eqval N.K N.M (fun i => (tv_ge N (tv N ρ X) X i).symm) A.φ (x.2 d f ρ)),
    (force_eqBlock N.K N.M A.n _).2 (fun i hi => ?_)⟩
  rw [tv_lt N _ X hi, tv_ge, tv_lt N ρ X hi]
  exact (N.M.P.obj d).refl _

theorem comp_rel {A B C : SObj} {θ η : GFm} (hη : IsArr T B C η) {c : N.D.Ob} {x : Tup N A.n c} {y : Tup N B.n c}
    {z : Tup N C.n c} (r1 : RelT N θ x y) (r2 : RelT N η y z) : RelT N (compF B.n C.n θ η) x z := fun d f ρ => by
  let σ := tv N ρ (resT N f x)
  have f1 := force_eqval N.K N.M (fun j => (tv_list N σ (resT N f y) j).symm) θ (r1 d f ρ)
  have f2 := force_eqval N.K N.M (fun j => (tv_tl N σ (resT N f y) (resT N f z) j).symm) η (r2 d f σ)
  exact force_eqval N.K N.M (tv_list N σ (resT N f z)) _
    (comp_intro T (Y := B) (Z := C) hη.1 N σ _ _ (len_witL N.M _ B.n) (len_witL N.M _ C.n) f1 f2)

/-- the functor F_N : C_T → Sh(D, K) -/
def FN : EFun (SynCat T) (ShCat N.K) where
  obj A := FSh N Kc A
  map θ := FMap N Kc hI θ.2
  map_resp {_ _} {θ θ'} h _ x := relT_uniq N hI θ'.2 (arreq_rel N h (fmap_rel N Kc hI θ.2 x)) (fmap_rel N Kc hI θ'.2 x)
  map_id A _ x := relT_uniq N hI (id_arr T A) (fmap_rel N Kc hI (id_arr T A) x) (id_rel N A x)
  map_comp {_ _ _} θ η _ x := relT_uniq N hI (comp_arr T θ.2 η.2) (fmap_rel N Kc hI (comp_arr T θ.2 η.2) x)
    (comp_rel N η.2 (fmap_rel N Kc hI θ.2 x) (fmap_rel N Kc hI η.2 _))

end Gt

end Found

#print axioms Found.Gt.arreq_rel
#print axioms Found.Gt.id_rel
#print axioms Found.Gt.comp_rel
#print axioms Found.Gt.FN
#print axioms Found.Gt.tv_tl
