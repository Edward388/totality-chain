/-
  lib/BeqList.lean — T46 shared library (Boolean equality of lists and membership, without decidability instances):
    beqB, beqB_eq               Bool equality, sound
    beqL f, beqL_eq             lists compared entrywise with a sound test f
    beqL_refl                   f reflexive ⇒ beqL f l l = true
    memL f, memL_mem            Boolean membership with a sound test, giving an index with l[i] = a (nthOpt)
    beqPair, beqPair_eq         pairs
    beqN, beqLN, beqLB          ready instances for Nat, List Nat, List Bool
  All by four-way patterns (no overlapping wildcards), so no propext. Meant to replace the per-file copies
  (e.g. totality2 bsd/TP*.lean beqB/beqL/beqCL).
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibBeqList

theorem and_split {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x with
  | true => exact ⟨rfl, h⟩
  | false => exact Bool.noConfusion h

theorem or_split {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  cases x with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

def beqB : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

theorem beqB_eq : ∀ a b : Bool, beqB a b = true → a = b
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h
  | false, false, _ => rfl

theorem beqB_refl : ∀ a : Bool, beqB a a = true
  | true => rfl
  | false => rfl

variable {α β : Type}

def beqL (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: m => f a b && beqL f l m

theorem beqL_eq (f : α → α → Bool) (hf : ∀ a b, f a b = true → a = b) :
    ∀ l m : List α, beqL f l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: l, b :: m, h => by
    obtain ⟨h1, h2⟩ := and_split h
    rw [hf a b h1, beqL_eq f hf l m h2]

theorem beqL_refl (f : α → α → Bool) (hf : ∀ a, f a a = true) : ∀ l : List α, beqL f l l = true
  | [] => rfl
  | a :: l => by
    show (f a a && beqL f l l) = true
    rw [hf a, beqL_refl f hf l]; rfl

def nthOpt : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => nthOpt l i

def memL (f : α → α → Bool) (a : α) : List α → Bool
  | [] => false
  | b :: l => f a b || memL f a l

theorem memL_mem (f : α → α → Bool) (hf : ∀ a b, f a b = true → a = b) (a : α) :
    ∀ l : List α, memL f a l = true → ∃ i, nthOpt l i = some a
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    cases or_split h with
    | inl e => exact ⟨0, by rw [hf a b e]; rfl⟩
    | inr e =>
      obtain ⟨i, hi⟩ := memL_mem f hf a l e
      exact ⟨i + 1, hi⟩

def beqPair (f : α → α → Bool) (g : β → β → Bool) (x y : α × β) : Bool := f x.1 y.1 && g x.2 y.2

theorem beqPair_eq (f : α → α → Bool) (g : β → β → Bool) (hf : ∀ a b, f a b = true → a = b)
    (hg : ∀ a b, g a b = true → a = b) (x y : α × β) (h : beqPair f g x y = true) : x = y := by
  obtain ⟨h1, h2⟩ := and_split h
  cases x with
  | mk x1 x2 => cases y with
    | mk y1 y2 =>
      have e1 : x1 = y1 := hf x1 y1 h1
      have e2 : x2 = y2 := hg x2 y2 h2
      rw [e1, e2]

/-! ### Ready instances -/

def beqN (a b : Nat) : Bool := Nat.beq a b

theorem beqN_eq (a b : Nat) (h : beqN a b = true) : a = b := Nat.eq_of_beq_eq_true h

def beqLN : List Nat → List Nat → Bool := beqL beqN
def beqLB : List Bool → List Bool → Bool := beqL beqB

theorem beqLN_eq (l m : List Nat) (h : beqLN l m = true) : l = m := beqL_eq beqN beqN_eq l m h
theorem beqLB_eq (l m : List Bool) (h : beqLB l m = true) : l = m := beqL_eq beqB beqB_eq l m h

/-- Example: membership of a Bool vector, as in the TP files. -/
theorem ex_mem : ∃ i, nthOpt [[false, true], [true, true]] i = some [true, true] :=
  memL_mem beqLB beqLB_eq [true, true] _ rfl

end LibBeqList

#print axioms LibBeqList.beqB_eq
#print axioms LibBeqList.beqB_refl
#print axioms LibBeqList.beqL_eq
#print axioms LibBeqList.beqL_refl
#print axioms LibBeqList.memL_mem
#print axioms LibBeqList.beqPair_eq
#print axioms LibBeqList.beqN_eq
#print axioms LibBeqList.beqLN_eq
#print axioms LibBeqList.beqLB_eq
#print axioms LibBeqList.ex_mem

#print axioms LibBeqList.and_split
#print axioms LibBeqList.or_split
