/-
  T158–T161, T203, T204. found/MetaFrameworks — other people's meta-
  frameworks as points of the same coordinates (known range):
  * LF (T160): judgments as types — `pf φ` is the type of derivations; the
    encoding is adequate: pf φ ⟺ Hilbert/ND derivability (T143).
  * Dedukti / λΠ-modulo (T159): rewrite rules are definitional equations;
    the shallow embedding prf (a ⇒ b) ⟶ (prf a → prf b) holds by rfl.
  * Isabelle/Pure (T161): the meta-logic ⋀, ⟹ is intuitionistic higher-order
    logic on Ω (T73, T114); its rules are sound (introduction/elimination).
  * MMT (T158): theory graphs = institutions (T157) with composable
    morphisms; satisfaction is functorial along composites.
  * Metamath (T203): proofs are substitution instances of schemes plus MP;
    Hilbert derivability is closed under substitution of formulas for
    variables.
  * Mizar (T204): Tarski–Grothendieck (T162) with classical logic (T66, T89).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Hilbert
import found.Institutions
import found.MacLane
import found.ZF

namespace Found

namespace Meta

open Prp

/-! ## LF -/

def pf (φ : Form) : Prop := HD (fun _ => False) φ

theorem lf_adequate (φ : Form) : pf φ ↔ PD true (fun _ => False) φ := hilbert_iff_nd _ φ

/-! ## Dedukti: rewriting as definitional equality -/

def prf (v : Nat → Prop) : Form → Prop
  | .var n => v n
  | .bot => False
  | .and a b => prf v a ∧ prf v b
  | .or a b => prf v a ∨ prf v b
  | .imp a b => prf v a → prf v b

theorem dedukti_rule (v : Nat → Prop) (a b : Form) : prf v (.imp a b) = (prf v a → prf v b) := rfl

/-! ## Isabelle/Pure -/

theorem pure_imp_intro {A B : Prop} (h : A → B) : A → B := h
theorem pure_imp_elim {A B : Prop} (h : A → B) (a : A) : B := h a
theorem pure_all_intro {α : Type} {P : α → Prop} (h : ∀ x, P x) : ∀ x, P x := h
theorem pure_all_elim {α : Type} {P : α → Prop} (h : ∀ x, P x) (t : α) : P t := h t

/-! ## MMT: theory morphisms compose -/

theorem mmt_compose {A B C : Type} (σ : A → B) (τ : B → C) (v : C → Prop) (φ : Inst.PF A) :
    Inst.sat v (Inst.ren τ (Inst.ren σ φ)) ↔ Inst.sat (fun a => v (τ (σ a))) φ :=
  (Inst.condition τ v _).trans (Inst.condition σ (fun b => v (τ b)) φ)

/-! ## Metamath: closure under substitution -/

def subst (s : Nat → Form) : Form → Form
  | .var n => s n
  | .bot => .bot
  | .and a b => .and (subst s a) (subst s b)
  | .or a b => .or (subst s a) (subst s b)
  | .imp a b => .imp (subst s a) (subst s b)

theorem metamath_subst (s : Nat → Form) {φ : Form} (d : HD (fun _ => False) φ) :
    HD (fun _ => False) (subst s φ) := by
  induction d with
  | hyp g => exact g.elim
  | k a b => exact .k _ _
  | s a b c => exact .s _ _ _
  | andI a b => exact .andI _ _
  | andE1 a b => exact .andE1 _ _
  | andE2 a b => exact .andE2 _ _
  | orI1 a b => exact .orI1 _ _
  | orI2 a b => exact .orI2 _ _
  | orE a b c => exact .orE _ _ _
  | efq a => exact .efq _
  | mp _ _ ihf iha => exact .mp ihf iha

/-! ## Mizar: TG + classical -/

theorem mizar (lem : ∀ p : Prop, p ∨ ¬ p) (a : WF.V.{0}) :
    WF.Mem (Groth.lift a) Groth.U ∧ ((∃ x, WF.Mem x a) → ∃ m, ZF.Minimal a m) :=
  ⟨Zermelo.tg a, ZF.foundation_classical lem a⟩

end Meta

end Found

#print axioms Found.Meta.lf_adequate
#print axioms Found.Meta.dedukti_rule
#print axioms Found.Meta.pure_all_elim
#print axioms Found.Meta.mmt_compose
#print axioms Found.Meta.metamath_subst
#print axioms Found.Meta.mizar
#print axioms Found.Meta.pure_imp_intro
#print axioms Found.Meta.pure_imp_elim
#print axioms Found.Meta.pure_all_intro
