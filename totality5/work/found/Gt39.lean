/-
  T194 (classifying topos), part 39. found/Gt39 — the universal structure
  is closed for the countable syntactic coverage: its carrier is a sheaf
  (subcanonicity) and its relations are local.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt38

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

theorem ext_agree1 {C : ECat.{0, 0}} (M : @GStr C) {c : C.Ob} (n : Nat) {τ τ' : Nat → (M.P.obj c).car}
    (h : ∀ j, j < n → (M.P.obj c).eqv (τ j) (τ' j)) (v : (M.P.obj c).car) :
    ∀ m, m < 1 + n → (M.P.obj c).eqv (extV M τ v m) (extV M τ' v m)
  | 0, _ => (M.P.obj c).refl _
  | j + 1, hm => h j (Nat.lt_of_succ_lt_succ (show j + 1 < n + 1 by rw [Nat.add_comm n 1]; exact hm))

theorem lr_compI (N : SModel T) {A B : SObj} (f : (SynCat T).Hom B A) {c : N.D.Ob} (σ τ : Nat → (N.M.P.obj c).car)
    (ys : List (N.M.P.obj c).car) (hyl : lenG ys = A.n) (ff : force N.K N.M c (extLV N.M σ ys) f.1)
    (he : ∀ i, i < A.n → (N.M.P.obj c).eqv (extLV N.M σ ys i) (τ i)) :
    (l : List ((SynCat T).Hom A U1)) → (vs : List (N.M.P.obj c).car) →
      LR T N τ l vs → LR T N σ (lmapG (fun a => (SynCat T).comp f a) l) vs
  | [], [], _ => trivial
  | a :: l, v :: vs, ⟨h1, h2⟩ => ⟨comp_intro T (Y := A) (Z := U1) a.2.1 N σ ys [v] hyl rfl ff
      (force_agree N.K N.M _ (1 + A.n) a.2.1 (ext_agree1 N.M A.n (fun j hj => (N.M.P.obj c).symm (he j hj)) v) h1),
      lr_compI N f σ τ ys hyl ff he l vs h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem relU_loc (K : CP.Classical') (R : Nat) (A : SObj) (l : List ((SynCat T).Hom A U1)) (S : Sieve (SynCat T) A)
    (hS : (JTc T K).cov S)
    (h : ∀ B (u : (SynCat T).Hom B A), S.S u → relU T R B (lmapG (fun a => (SynCat T).comp u a) l)) :
    relU T R A l := by
  intro N c σ vs hφ hl
  match hS with
  | ⟨F, hF, hcov⟩ =>
  exact N.closed.rel_loc R c vs _ (hcov N c σ hφ) (fun d g ⟨n, σ', ys, hyl, he, hf⟩ =>
    h _ (F.u n) (hF n) N d σ' _ ((F.u n).2.2.1 N d σ' ys hyl hf).1
      (lr_compI T N (F.u n) σ' (resV N.M g σ) ys hyl hf he l _ (lr_res T N g σ l vs hl)))

theorem u_closed (K : CP.Classical') : Closed (JTc T K) (UStr T) :=
  ⟨sheaf_sep (JTc T K) _ (yo_sheaf T K U1), fun R A l S hS h => relU_loc T K R A l S hS h⟩

end Gt

end Found

#print axioms Found.Gt.lr_compI
#print axioms Found.Gt.relU_loc
#print axioms Found.Gt.u_closed
#print axioms Found.Gt.ext_agree1
