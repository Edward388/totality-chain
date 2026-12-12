/-
  lang/FindNat — unbounded search from an existence proof, without choice (LGL P2d-0, T4, Tr23f-2a: turning
  "∃ n, P n" with P decidable into a computed n, for the levels of the tower). For P : ℕ → Bool with ∃ k, P k = true,
  findN P h is the first n ≥ 0 with P n = true, defined by recursion on the accessibility (Acc) of 0 for the
  relation "m = n + 1 and P n = false"; Acc is a Prop with large elimination, so no axiom is used.
      P (findN P h) = true,   ∀ m < findN P h, P m = false.                              (find_spec, find_least)
    Step, acc_of, findFrom, bdich, step_eq, unfold_from, from_spec, from_least, findN, find_spec, find_least
  Lean 4 core only; proofs by hand, no axioms.
-/

namespace FindNat

/-- one search step: m = n + 1 and P n failed. -/
def Step (P : Nat → Bool) (m n : Nat) : Prop := m = n + 1 ∧ P n = false

theorem acc_of (P : Nat → Bool) (k : Nat) (hk : P k = true) : ∀ d n, n + d = k → Acc (Step P) n
  | 0, n, e => Acc.intro n (fun _ hm => by
      have e' : n = k := e
      have h2 : P n = false := hm.2
      rw [e', hk] at h2
      exact Bool.noConfusion h2)
  | d + 1, n, e => Acc.intro n (fun m hm => by
      have h1 : m = n + 1 := hm.1
      rw [h1]
      exact acc_of P k hk d (n + 1) ((Nat.succ_add n d).trans e))

/-- the search from n. -/
noncomputable def findFrom (P : Nat → Bool) (n : Nat) (a : Acc (Step P) n) : Nat :=
  Acc.rec (motive := fun _ _ => Nat)
    (fun n _ ih => Bool.rec (motive := fun b => P n = b → Nat) (fun hf => ih (n + 1) ⟨rfl, hf⟩) (fun _ => n) (P n) rfl) a

theorem bdich : ∀ b : Bool, b = true ∨ b = false
  | true => Or.inl rfl
  | false => Or.inr rfl

theorem step_eq (P : Nat → Bool) (n : Nat) (F : P n = false → Nat) (T : P n = true → Nat) :
    ∀ (b : Bool) (e : P n = b), Bool.rec (motive := fun b => P n = b → Nat) F T (P n) rfl
      = Bool.rec (motive := fun b => P n = b → Nat) F T b e := by
  intro b e
  cases e
  rfl

theorem unfold_from (P : Nat → Bool) (n : Nat) (h : ∀ y, Step P y n → Acc (Step P) y) :
    findFrom P n (Acc.intro n h) = Bool.rec (motive := fun b => P n = b → Nat)
      (fun hf => findFrom P (n + 1) (h (n + 1) ⟨rfl, hf⟩)) (fun _ => n) (P n) rfl := rfl

theorem from_spec (P : Nat → Bool) : ∀ (n : Nat) (a : Acc (Step P) n), P (findFrom P n a) = true := by
  intro n a
  induction a with
  | intro n h ih =>
    rw [unfold_from P n h]
    cases bdich (P n) with
    | inl hb =>
      rw [step_eq P n _ _ true hb]
      exact hb
    | inr hb =>
      rw [step_eq P n _ _ false hb]
      exact ih (n + 1) ⟨rfl, hb⟩

theorem from_least (P : Nat → Bool) : ∀ (n : Nat) (a : Acc (Step P) n) (m : Nat), n ≤ m → m < findFrom P n a →
    P m = false := by
  intro n a
  induction a with
  | intro n h ih =>
    intro m hnm hm
    rw [unfold_from P n h] at hm
    cases bdich (P n) with
    | inl hb =>
      rw [step_eq P n _ _ true hb] at hm
      exact absurd (Nat.lt_of_le_of_lt hnm hm) (Nat.lt_irrefl n)
    | inr hb =>
      rw [step_eq P n _ _ false hb] at hm
      cases Nat.eq_or_lt_of_le hnm with
      | inl e => rw [← e]; exact hb
      | inr hlt => exact ih (n + 1) ⟨rfl, hb⟩ m hlt hm

/-- **the first n with P n = true**, computed from a proof that one exists. -/
noncomputable def findN (P : Nat → Bool) (h : Exists fun k => P k = true) : Nat :=
  findFrom P 0 (match h with | ⟨k, hk⟩ => acc_of P k hk k 0 (Nat.zero_add k))

theorem find_spec (P : Nat → Bool) (h : Exists fun k => P k = true) : P (findN P h) = true :=
  from_spec P 0 _

theorem find_least (P : Nat → Bool) (h : Exists fun k => P k = true) (m : Nat) (hm : m < findN P h) : P m = false :=
  from_least P 0 _ m (Nat.zero_le m) hm

end FindNat

#print axioms FindNat.Step
#print axioms FindNat.acc_of
#print axioms FindNat.findFrom
#print axioms FindNat.bdich
#print axioms FindNat.step_eq
#print axioms FindNat.unfold_from
#print axioms FindNat.from_spec
#print axioms FindNat.from_least
#print axioms FindNat.findN
#print axioms FindNat.find_spec
#print axioms FindNat.find_least
