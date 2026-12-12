/-
  T71. found/ManyValued — many-valued and fuzzy logics as conditions.

  * Prelinearity (a → b) ∨ (b → a) = ⊤ on a Heyting algebra: Gödel–Dummett
    logic = intuitionistic logic + prelinearity, sound in prelinear Heyting
    algebras (e.g. every chain, the three-element one).
  * Intuitionistic logic does not prove prelinearity (five-element algebra
    0 < a, b < a ∨ b < 1).
  * Residuated models (T68): integral + idempotent ⊗ is a Heyting algebra;
    adding involution ¬¬a = a (MV) gives a Boolean algebra: MV + idempotent
    = classical.  Łukasiewicz Ł3 is MV, integral, prelinear, not idempotent.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Relevant
import found.Classical


universe u

namespace Found

namespace MV

open Prp

/-! ## Gödel–Dummett: prelinearity -/

def Prelinear (H : HA.{u}) : Prop := ∀ a b, H.le H.top (H.join (H.imp a b) (H.imp b a))

def prelin (p q : Form) : Form := .or (.imp p q) (.imp q p)

def PL (Γ : Form → Prop) : Form → Prop := fun x => Γ x ∨ ∃ p q, x = prelin p q

/-- Gödel–Dummett derivability -/
def GD (Γ : Form → Prop) (φ : Form) : Prop := PD true (PL Γ) φ

theorem gd_sound (H : HA.{u}) (hP : Prelinear H) {φ : Form} (d : GD (fun _ => False) φ)
    (v : Nat → H.car) : H.le H.top (interp H v H.bot φ) :=
  soundness H d v H.bot (fun _ => H.bot_le) H.top (fun _ k => k.elim (fun g => g.elim)
    (fun ⟨_, _, q⟩ => q ▸ hP _ _))

theorem three_prelinear : Prelinear Three.HA3 := fun a b => by cases a <;> cases b <;> exact trivial

/-- the five-element Heyting algebra 0 < a, b < c < 1 -/
inductive F5 where
  | zz : F5
  | a : F5
  | b : F5
  | c : F5
  | one : F5

namespace F5

def le : F5 → F5 → Prop
  | zz, zz => True
  | zz, a => True
  | zz, b => True
  | zz, c => True
  | zz, one => True
  | a, zz => False
  | a, a => True
  | a, b => False
  | a, c => True
  | a, one => True
  | b, zz => False
  | b, a => False
  | b, b => True
  | b, c => True
  | b, one => True
  | c, zz => False
  | c, a => False
  | c, b => False
  | c, c => True
  | c, one => True
  | one, zz => False
  | one, a => False
  | one, b => False
  | one, c => False
  | one, one => True

def meet : F5 → F5 → F5
  | zz, zz => zz
  | zz, a => zz
  | zz, b => zz
  | zz, c => zz
  | zz, one => zz
  | a, zz => zz
  | a, a => a
  | a, b => zz
  | a, c => a
  | a, one => a
  | b, zz => zz
  | b, a => zz
  | b, b => b
  | b, c => b
  | b, one => b
  | c, zz => zz
  | c, a => a
  | c, b => b
  | c, c => c
  | c, one => c
  | one, zz => zz
  | one, a => a
  | one, b => b
  | one, c => c
  | one, one => one

def join : F5 → F5 → F5
  | zz, zz => zz
  | zz, a => a
  | zz, b => b
  | zz, c => c
  | zz, one => one
  | a, zz => a
  | a, a => a
  | a, b => c
  | a, c => c
  | a, one => one
  | b, zz => b
  | b, a => c
  | b, b => b
  | b, c => c
  | b, one => one
  | c, zz => c
  | c, a => c
  | c, b => c
  | c, c => c
  | c, one => one
  | one, zz => one
  | one, a => one
  | one, b => one
  | one, c => one
  | one, one => one

def imp : F5 → F5 → F5
  | zz, zz => one
  | zz, a => one
  | zz, b => one
  | zz, c => one
  | zz, one => one
  | a, zz => b
  | a, a => one
  | a, b => b
  | a, c => one
  | a, one => one
  | b, zz => a
  | b, a => a
  | b, b => one
  | b, c => one
  | b, one => one
  | c, zz => zz
  | c, a => a
  | c, b => b
  | c, c => one
  | c, one => one
  | one, zz => zz
  | one, a => a
  | one, b => b
  | one, c => c
  | one, one => one

def HA5 : HA.{0} where
  car := F5
  le := le
  le_refl x := by cases x <;> exact trivial
  le_trans {x y z} := by
    cases x <;> cases y <;> cases z <;> intro p q <;> first | exact trivial | exact p.elim | exact q.elim
  top := one
  bot := zz
  meet := meet
  join := join
  imp := imp
  le_top x := by cases x <;> exact trivial
  bot_le x := by cases x <;> exact trivial
  meet_l x y := by cases x <;> cases y <;> exact trivial
  meet_r x y := by cases x <;> cases y <;> exact trivial
  meet_univ {x y z} := by
    cases x <;> cases y <;> cases z <;> intro p q <;> first | exact trivial | exact p.elim | exact q.elim
  join_l x y := by cases x <;> cases y <;> exact trivial
  join_r x y := by cases x <;> cases y <;> exact trivial
  join_univ {x y z} := by
    cases x <;> cases y <;> cases z <;> intro p q <;> first | exact trivial | exact p.elim | exact q.elim
  imp_adj {x y z} := by cases x <;> cases y <;> cases z <;> exact ⟨fun p => p, fun p => p⟩

end F5

theorem f5_not_prelinear : ¬ Prelinear F5.HA5 := fun h => h F5.a F5.b

/-- intuitionistic logic does not prove prelinearity -/
theorem int_not_prelin : ¬ PD true (fun _ => False) (prelin (.var 0) (.var 1)) :=
  fun d => valid F5.HA5 d (fun n => match n with | 0 => F5.a | _ => F5.b) F5.zz
    (fun _ x => by cases x <;> exact trivial)

/-- Gödel–Dummett proves prelinearity -/
theorem gd_prelin (p q : Form) : GD (fun _ => False) (prelin p q) := .hyp (Or.inr ⟨p, q, rfl⟩)

/-! ## Residuated side: MV, idempotence, Boolean -/

open Lin

def Integral (M : CRL) : Prop := ∀ a, M.le a M.one
def Idempotent (M : CRL) : Prop := ∀ a, M.le a (M.tens a a)
def Involutive (M : CRL) : Prop := ∀ a, M.le (M.lolli (M.lolli a M.zero) M.zero) a

theorem integral_weakening (M : CRL) (hI : Integral M) : Weakening M :=
  fun a b => M.le_trans (M.tens_mono (M.le_refl a) (hI b))
    (M.le_trans (M.tens_comm _ _) (M.unit1 a))

/-- integral + idempotent: a Heyting algebra (Gödel side) -/
def toHA' (M : CRL.{u}) (hI : Integral M) (hE : Idempotent M) : HA.{u} :=
  toHA M (integral_weakening M hI) hE

/-- MV + idempotent = Boolean: the classical corner -/
theorem mv_idem_boolean (M : CRL) (hI : Integral M) (hE : Idempotent M) (hV : Involutive M) :
    Boolean (toHA' M hI hE) := hV

theorem L3_integral : Integral L3.M3 := fun a => by cases a <;> rfl
theorem L3_involutive : Involutive L3.M3 := fun a => by cases a <;> rfl
theorem L3_not_idempotent : ¬ Idempotent L3.M3 := L3_not_contraction

/-- prelinearity in a residuated model: 1 ≤ (a ⊸ b) ∨ (b ⊸ a) -/
def RPrelinear (M : CRL) : Prop := ∀ a b, M.le M.one (M.pls (M.lolli a b) (M.lolli b a))

theorem L3_prelinear : RPrelinear L3.M3 := fun a b => by cases a <;> cases b <;> rfl

end MV

end Found

#print axioms Found.MV.gd_sound
#print axioms Found.MV.three_prelinear
#print axioms Found.MV.F5.HA5
#print axioms Found.MV.f5_not_prelinear
#print axioms Found.MV.int_not_prelin
#print axioms Found.MV.gd_prelin
#print axioms Found.MV.integral_weakening
#print axioms Found.MV.toHA'
#print axioms Found.MV.mv_idem_boolean
#print axioms Found.MV.L3_integral
#print axioms Found.MV.L3_involutive
#print axioms Found.MV.L3_not_idempotent
#print axioms Found.MV.L3_prelinear
