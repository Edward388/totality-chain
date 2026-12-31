/-
  T69. found/Relevant — substructural logics as two conditions on the same
  models (commutative residuated lattices with !, T68).

  * Weakening  W : a ⊗ b ≤ a        (affine)
  * Contraction C : a ≤ a ⊗ a        (relevant)
  linear = neither, affine = W, relevant = C, intuitionistic = W + C (T68 toHA).
  * Sugihara RM3 (−1 < 0 < 1) satisfies C but not W; Łukasiewicz Ł3 satisfies
    W but not C.  Hence linear logic proves neither p ⊸ (q ⊸ p) nor p ⊸ p ⊗ p,
    the relevant models validate contraction, the affine ones weakening.
  * Relevant and affine models with both conditions are Heyting algebras, so
    each corner of the square erases into intuitionistic logic.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Linear


universe u

namespace Found

namespace Lin

def Weakening (M : CRL) : Prop := ∀ a b, M.le (M.tens a b) a
def Contraction (M : CRL) : Prop := ∀ a, M.le a (M.tens a a)

/-! ## Sugihara RM3 -/

inductive RM where
  | n : RM
  | e : RM
  | p : RM

namespace RM

def rk : RM → Nat
  | n => 0
  | e => 1
  | p => 2

def le (a b : RM) : Prop := Nat.ble (rk a) (rk b) = true

def tens : RM → RM → RM
  | n, n => n
  | n, e => n
  | n, p => n
  | e, n => n
  | e, e => e
  | e, p => p
  | p, n => n
  | p, e => p
  | p, p => p

def lolli : RM → RM → RM
  | n, n => p
  | n, e => p
  | n, p => p
  | e, n => n
  | e, e => e
  | e, p => p
  | p, n => n
  | p, e => n
  | p, p => p

def wth : RM → RM → RM
  | n, n => n
  | n, e => n
  | n, p => n
  | e, n => n
  | e, e => e
  | e, p => e
  | p, n => n
  | p, e => e
  | p, p => p

def pls : RM → RM → RM
  | n, n => n
  | n, e => e
  | n, p => p
  | e, n => e
  | e, e => e
  | e, p => p
  | p, n => p
  | p, e => p
  | p, p => p

def bang : RM → RM
  | n => n
  | e => e
  | p => e

def M : CRL where
  car := RM
  le := le
  le_refl a := by cases a <;> rfl
  le_trans {a b c} := by cases a <;> cases b <;> cases c <;> intro x y <;> first | rfl | exact x | exact y
  one := e
  tens := tens
  lolli := lolli
  wth := wth
  pls := pls
  zero := n
  bang := bang
  tens_mono {a a' b b'} := by
    cases a <;> cases a' <;> cases b <;> cases b' <;> intro x y <;> first | rfl | exact x | exact y
  tens_comm a b := by cases a <;> cases b <;> rfl
  assoc1 a b c := by cases a <;> cases b <;> cases c <;> rfl
  assoc2 a b c := by cases a <;> cases b <;> cases c <;> rfl
  unit1 a := by cases a <;> rfl
  unit2 a := by cases a <;> rfl
  adj {a b c} := by cases a <;> cases b <;> cases c <;> exact ⟨fun x => x, fun x => x⟩
  wth_l a b := by cases a <;> cases b <;> rfl
  wth_r a b := by cases a <;> cases b <;> rfl
  wth_univ {a b c} := by cases a <;> cases b <;> cases c <;> intro x y <;> first | rfl | exact x | exact y
  pls_l a b := by cases a <;> cases b <;> rfl
  pls_r a b := by cases a <;> cases b <;> rfl
  pls_univ {a b c} := by cases a <;> cases b <;> cases c <;> intro x y <;> first | rfl | exact x | exact y
  zero_le a := by cases a <;> rfl
  bang_le a := by cases a <;> rfl
  bang_unit a := by cases a <;> rfl
  bang_dup a := by cases a <;> rfl

theorem tens_n (c : RM) : tens n c = n := by cases c <;> rfl
theorem tens_e (c : RM) : tens e c = c := by cases c <;> rfl

theorem ctx_bang : (l : List RM) → M.ctx (l.map bang) = e ∨ M.ctx (l.map bang) = n
  | [] => Or.inl rfl
  | n :: _ => Or.inr (tens_n _)
  | e :: l => match ctx_bang l with
    | Or.inl q => Or.inl ((tens_e _).trans q)
    | Or.inr q => Or.inr ((tens_e _).trans q)
  | p :: l => match ctx_bang l with
    | Or.inl q => Or.inl ((tens_e _).trans q)
    | Or.inr q => Or.inr ((tens_e _).trans q)

theorem key : (c a : RM) → (c = e ∨ c = n) → le c a → le c (bang a)
  | e, n, _, k => k
  | e, e, _, _ => rfl
  | e, p, _, _ => rfl
  | n, _, _, _ => rfl
  | p, _, q, _ => q.elim (fun r => RM.noConfusion r) (fun r => RM.noConfusion r)

theorem prom : M.PromOK := fun l a k => key _ a (ctx_bang l) k

theorem contraction : Contraction M := fun a => by cases a <;> rfl

theorem not_weakening : ¬ Weakening M := fun h => Bool.noConfusion (h e p)

end RM

/-! ## The square -/

theorem L3_weakening : Weakening L3.M3 := fun a b => by cases a <;> cases b <;> rfl

theorem L3_not_contraction : ¬ Contraction L3.M3 := fun h => Bool.noConfusion (h L3.h)

/-- linear logic does not prove weakening p ⊸ (q ⊸ p) -/
theorem no_weakening : ¬ LD [] (.lolli (.var 0) (.lolli (.var 1) (.var 0))) :=
  fun d => Bool.noConfusion
    (soundness RM.M (fun k => match k with | 0 => RM.e | _ => RM.p) RM.prom d)

/-- every Heyting algebra (as a model) has both weakening and contraction -/
theorem ofHA_weakening (H : HA.{u}) : Weakening (ofHA H) := fun a b => H.meet_l a b
theorem ofHA_contraction (H : HA.{u}) : Contraction (ofHA H) :=
  fun a => H.meet_univ (H.le_refl a) (H.le_refl a)

/-- relevant + affine = intuitionistic: both conditions give a Heyting algebra -/
def relAffToHA (M : CRL.{u}) (w : Weakening M) (c : Contraction M) : HA.{u} := toHA M w c

end Lin

end Found

#print axioms Found.Lin.RM.M
#print axioms Found.Lin.RM.prom
#print axioms Found.Lin.RM.contraction
#print axioms Found.Lin.RM.not_weakening
#print axioms Found.Lin.L3_weakening
#print axioms Found.Lin.L3_not_contraction
#print axioms Found.Lin.no_weakening
#print axioms Found.Lin.ofHA_weakening
#print axioms Found.Lin.ofHA_contraction
#print axioms Found.Lin.relAffToHA
#print axioms Found.Lin.RM.tens_n
#print axioms Found.Lin.RM.tens_e
#print axioms Found.Lin.RM.ctx_bang
#print axioms Found.Lin.RM.key
