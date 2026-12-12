/-
  T194 (classifying topos), part 38. found/Gt38 — the structure of the
  universal model on the syntactic site: the carrier is Hom(-, [y : ⊤]); a
  relation R holds of a list of elements at A when, in every sheaf model,
  values of the elements over A satisfy R.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt37

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

/-- the elements have the values vs over σ -/
def LR (N : SModel T) {A : SObj} {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car) :
    List ((SynCat T).Hom A U1) → List (N.M.P.obj c).car → Prop
  | [], [] => True
  | a :: l, v :: vs => force N.K N.M c (extV N.M σ v) a.1 ∧ LR N σ l vs
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem lr_res (N : SModel T) {A : SObj} {c d : N.D.Ob} (g : N.D.Hom d c) (σ : Nat → (N.M.P.obj c).car) :
    (l : List ((SynCat T).Hom A U1)) → (vs : List (N.M.P.obj c).car) → LR T N σ l vs →
      LR T N (resV N.M g σ) l (lmapG (N.M.P.map g) vs)
  | [], [], _ => trivial
  | _ :: l, _ :: vs, ⟨h1, h2⟩ => ⟨force_resp N.K N.M _ (ext_res N.M g σ _) (force_stable N.K N.M _ g _ h1),
      lr_res N g σ l vs h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem lr_leq (N : SModel T) {A : SObj} {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car) :
    (l l' : List ((SynCat T).Hom A U1)) → (vs : List (N.M.P.obj c).car) →
      LEq (yo (SynCat T) U1) A l l' → LR T N σ l' vs → LR T N σ l vs
  | [], [], [], _, _ => trivial
  | _ :: l, _ :: l', _ :: vs, ⟨e, el⟩, ⟨h1, h2⟩ => ⟨(e N _ σ [_] rfl).2 h1, lr_leq N σ l l' vs el h2⟩
  | [], [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | [], _ :: _, _, e, _ => e.elim
  | _ :: _, [], _, e, _ => e.elim

theorem lr_comp (N : SModel T) {A B : SObj} (f : (SynCat T).Hom B A) {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car)
    (ys : List (N.M.P.obj c).car) (hyl : lenG ys = A.n) (ff : force N.K N.M c (extLV N.M σ ys) f.1) :
    (l : List ((SynCat T).Hom A U1)) → (vs : List (N.M.P.obj c).car) →
      LR T N σ (lmapG (fun a => (SynCat T).comp f a) l) vs → LR T N (extLV N.M σ ys) l vs
  | [], [], _ => trivial
  | a :: l, _ :: vs, ⟨h1, h2⟩ => ⟨comp_elim T f.2 a.2 N σ ys [_] hyl rfl h1 ff, lr_comp N f σ ys hyl ff l vs h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- the relations of the universal model -/
def relU (R : Nat) (A : SObj) (l : List ((SynCat T).Hom A U1)) : Prop :=
  ∀ (N : SModel T) c (σ : Nat → (N.M.P.obj c).car) (vs : List (N.M.P.obj c).car),
    force N.K N.M c σ A.φ → LR T N σ l vs → N.M.rel R c vs

/-- the universal structure -/
def UStr : @GStr (SynCat T) where
  P := yo (SynCat T) U1
  rel := relU T
  rel_resp := fun _ _ l l' e h N c σ vs hφ hl => h N c σ vs hφ (lr_leq T N σ l l' vs e hl)
  rel_stable := fun R {_ _} f l h N c σ vs hφ hl =>
    N.closed.rel_loc R c vs _ (exN_wit N.K N.M _ _ σ (f.2.2.2.1 N c σ hφ)) (fun d k ⟨ys, hyl, ff⟩ =>
      h N d (extLV N.M (resV N.M k σ) ys) _ (f.2.2.1 N d _ ys hyl ff).2
        (lr_comp T N f (resV N.M k σ) ys hyl ff l _ (lr_res T N k σ _ vs hl)))

end Gt

end Found

#print axioms Found.Gt.lr_res
#print axioms Found.Gt.lr_leq
#print axioms Found.Gt.lr_comp
#print axioms Found.Gt.UStr
