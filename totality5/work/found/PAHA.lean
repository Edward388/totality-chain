/-
  T83. found/PAHA — arithmetic theories as conditions on an arithmetic
  structure (M, 0, S, +, ·), a free parameter.
  * Robinson Q: the seven axioms; PA/HA = Q + induction for all predicates
    (HA when read with intuitionistic logic, PA with the classical
    condition, T66; the double-negation line PA → HA is T77).
  * PRA = primitive recursive functions (T81) with quantifier-free
    induction (cited as the finitist point, T200).
  * The standard ℕ (the core's NNO, T86) satisfies Q and full induction;
    a one-point structure fails Q (0 ≠ S x).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace PA

universe u

structure ArStr where
  M : Type u
  z : M
  s : M → M
  add : M → M → M
  mul : M → M → M

def Q (A : ArStr.{u}) : Prop :=
  (∀ x, A.s x ≠ A.z) ∧ (∀ x y, A.s x = A.s y → x = y) ∧ (∀ x, x = A.z ∨ ∃ y, x = A.s y) ∧
  (∀ x, A.add x A.z = x) ∧ (∀ x y, A.add x (A.s y) = A.s (A.add x y)) ∧
  (∀ x, A.mul x A.z = A.z) ∧ (∀ x y, A.mul x (A.s y) = A.add (A.mul x y) x)

def Ind (A : ArStr.{u}) : Prop := ∀ P : A.M → Prop, P A.z → (∀ x, P x → P (A.s x)) → ∀ x, P x

def PAStr (A : ArStr.{u}) : Prop := Q A ∧ Ind A

def natStr : ArStr.{0} := ⟨Nat, 0, Nat.succ, Nat.add, Nat.mul⟩

theorem nat_Q : Q natStr :=
  ⟨fun _ e => Nat.noConfusion e, fun _ _ e => Nat.succ.inj e,
   fun (x : Nat) => match x with | 0 => Or.inl rfl | y + 1 => Or.inr ⟨y, rfl⟩,
   fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem nat_Ind : Ind natStr := fun P h0 hs x => by
  induction x with
  | zero => exact h0
  | succ n ih => exact hs n ih

theorem nat_PA : PAStr natStr := ⟨nat_Q, nat_Ind⟩

def oneStr : ArStr.{0} := ⟨Unit, (), fun _ => (), fun _ _ => (), fun _ _ => ()⟩

theorem one_not_Q : ¬ Q oneStr := fun h => h.1 () rfl

/-- in any PA structure, every element is reached from 0 (induction) -/
theorem reach (A : ArStr.{u}) (h : PAStr A) : ∀ x : A.M, x = A.z ∨ ∃ y, x = A.s y :=
  h.2 _ (Or.inl rfl) (fun x _ => Or.inr ⟨x, rfl⟩)

end PA

end Found

#print axioms Found.PA.nat_Q
#print axioms Found.PA.nat_Ind
#print axioms Found.PA.nat_PA
#print axioms Found.PA.one_not_Q
#print axioms Found.PA.reach
