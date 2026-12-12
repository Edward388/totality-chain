/-
  T89. found/ZF — ZF and ZFC as points: the IZF point (T88) with the
  classical condition on the truth-value coordinate.

  * ZF = IZF + excluded middle: under the condition LEM, foundation takes its
    classical form (every inhabited set has an ∈-minimal element), derived
    from ∈-induction (T109) — the constructive part needs no LEM, LEM is used
    only to remove a double negation.
  * Without LEM the same coordinate proves the double-negated form
    (constructively): the ZF ↪ IZF double-negation translation (Friedman,
    cited) is the line from this point to T88.
  * ZFC = ZF + choice; choice ⇒ LEM (Diaconescu, T87 reused at the setoid
    coordinate), so the ZFC condition reduces to choice.

  Lean 4 core only, hand-written proofs, no axioms (LEM is a hypothesis).
-/
import found.IZF
import found.Setoid


universe u

namespace Found

namespace ZF

open WF

def Minimal (a m : V.{u}) : Prop := Mem m a ∧ ¬ ∃ y : V.{u}, Mem y m ∧ Mem y a

/-- constructively: an inhabited set cannot lack ∈-minimal elements -/
theorem not_not_minimal (a : V.{u}) (h : ∃ x : V.{u}, Mem x a) : ¬ ¬ ∃ m : V.{u}, Minimal a m := by
  intro hn
  have all : ∀ x : V.{u}, ¬ Mem x a :=
    mem_induction (fun x => ¬ Mem x a)
      (fun x y e hx hy => hx (mem_resp_left (eq_symm _ _ e) hy))
      (fun x ih hx => hn ⟨x, hx, fun ⟨y, hy, hya⟩ => ih y hy hya⟩)
  match h with
  | ⟨x, hx⟩ => exact all x hx

/-- with the classical condition: foundation in its ZF form -/
theorem foundation_classical (lem : ∀ p : Prop, p ∨ ¬ p) (a : V.{u}) (h : ∃ x : V.{u}, Mem x a) :
    ∃ m : V.{u}, Minimal a m :=
  (lem (∃ m : V.{u}, Minimal a m)).elim id (fun n => (not_not_minimal a h n).elim)

/-- the ZFC condition reduces to choice (Diaconescu at the setoid coordinate, T87) -/
theorem zfc_condition (ac : SetoidModel.SetoidAC) (a : V.{u}) (h : ∃ x : V.{u}, Mem x a) : ∃ m : V.{u}, Minimal a m :=
  foundation_classical (SetoidModel.ac_lem ac) a h

end ZF

end Found

#print axioms Found.ZF.not_not_minimal
#print axioms Found.ZF.foundation_classical
#print axioms Found.ZF.zfc_condition
