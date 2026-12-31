/-
  T194 (classifying topos), part 40. found/Gt40 — subobjects of A in the
  syntactic category: a formula ψ in the context of A that implies A.φ
  gives an inclusion arrow ⟨A.n, ψ⟩ → A; composing an element of A with the
  inclusion is restricting it to ψ. The image object of k elements under a
  formula ψ(v̄): A.φ ∧ ∃v̄ (graph ∧ ψ).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt39

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

def subO (A : SObj) (ψ : GFm) (hψ : FVg A.n ψ) : SObj := ⟨A.n, ψ, hψ⟩

theorem incl_arr (A : SObj) (ψ : GFm) (hψ : FVg A.n ψ)
    (hs : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ ψ → force N.K N.M c ρ A.φ) :
    IsArr T (subO A ψ hψ) A (idF (subO A ψ hψ)) :=
  have h := id_arr T (subO A ψ hψ)
  ⟨h.1, fun N c ρ ys hl f => ⟨(h.2.1 N c ρ ys hl f).1, hs N c _ (h.2.1 N c ρ ys hl f).2⟩, h.2.2.1, h.2.2.2⟩

def inclH (A : SObj) (ψ : GFm) (hψ : FVg A.n ψ)
    (hs : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ ψ → force N.K N.M c ρ A.φ) :
    (SynCat T).Hom (subO A ψ hψ) A := ⟨_, incl_arr T A ψ hψ hs⟩

theorem witL_agree {C : ECat.{0, 0}} (M : @GStr C) {c : C.Ob} (σ : Nat → (M.P.obj c).car) (n : Nat) :
    ∀ j, j < n → (M.P.obj c).eqv (extLV M σ (witL M σ n) j) (σ j) := fun j hj => by
  rw [witL_val M σ n σ j hj]; exact (M.P.obj c).refl _

theorem comp_incl (A : SObj) (ψ : GFm) (hψ : FVg A.n ψ)
    (hs : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ ψ → force N.K N.M c ρ A.φ)
    (a : (SynCat T).Hom A U1) (N : SModel T) {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car) (y : (N.M.P.obj c).car) :
    force N.K N.M c (extV N.M σ y) ((SynCat T).comp (inclH T A ψ hψ hs) a).1 ↔
      force N.K N.M c σ ψ ∧ force N.K N.M c (extV N.M σ y) a.1 := by
  have hwl : lenG (witL N.M σ A.n) = A.n := len_witL N.M σ A.n
  constructor
  · intro h
    have hB : force N.K N.M c σ ψ := (((SynCat T).comp (inclH T A ψ hψ hs) a).2.2.1 N c σ [y] rfl h).1
    have hi : force N.K N.M c (extLV N.M σ (witL N.M σ A.n)) (idF (subO A ψ hψ)) := id_hits T N (subO A ψ hψ) σ hB
    have g := comp_elim T (incl_arr T A ψ hψ hs) a.2 N σ (witL N.M σ A.n) [y] hwl rfl h hi
    exact ⟨hB, force_agree N.K N.M _ (1 + A.n) a.2.1 (ext_agree1 N.M A.n (witL_agree N.M σ A.n) y) g⟩
  · intro ⟨hB, ha⟩
    exact comp_intro T (Y := A) (Z := U1) a.2.1 N σ (witL N.M σ A.n) [y] hwl rfl (id_hits T N (subO A ψ hψ) σ hB)
      (force_agree N.K N.M _ (1 + A.n) a.2.1
        (ext_agree1 N.M A.n (fun j hj => (N.M.P.obj c).symm (witL_agree N.M σ A.n j hj)) y) ha)

/-- the image formula of k elements under ψ(v̄) -/
def imgF {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (ψ : GFm) : GFm :=
  .conj A.φ (exN k (.conj (grK T ρ k) ψ))

theorem fv_imgF {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (ψ : GFm) (hψ : FVg k ψ) :
    FVg A.n (imgF T ρ k ψ) :=
  ⟨A.fv, fv_exN k ⟨by rw [Nat.add_comm A.n k]; exact fv_grK T ρ k, fvg_mono ψ hψ (Nat.le_add_left k A.n)⟩⟩

theorem imgF_sub {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (ψ : GFm) :
    ∀ (N : SModel T) c (σ : Nat → (N.M.P.obj c).car), force N.K N.M c σ (imgF T ρ k ψ) → force N.K N.M c σ A.φ :=
  fun _ _ _ h => h.1

end Gt

end Found

#print axioms Found.Gt.incl_arr
#print axioms Found.Gt.comp_incl
#print axioms Found.Gt.fv_imgF
#print axioms Found.Gt.witL_agree
#print axioms Found.Gt.imgF_sub
