/-
  T197 line. found/BarInd — bar induction on Baire space, in the classical
  point: if B bars every infinite sequence (membership at depth n depends on
  the first n values), B ⊆ Q at every node, and Q is inductive
  (Q at all children ⇒ Q at the node), then Q holds at the root.
  Proof: otherwise dependent choice (the choice operator) builds a path
  through nodes outside Q, which never meets the bar.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ClassicalPoint

namespace Found

namespace BI

open CP

/-- a node: the first n values of a sequence s -/
abbrev Node := (Nat → Nat) × Nat

def Agree (α β : Nat → Nat) (k : Nat) : Prop := ∀ i, i < k → α i = β i

def ext (s : Nat → Nat) (k v : Nat) : Nat → Nat := fun i =>
  match Nat.decEq i k with
  | .isTrue _ => v
  | .isFalse _ => s i

theorem ext_lt (s : Nat → Nat) (k v i : Nat) (h : i < k) : ext s k v i = s i := by
  unfold ext
  cases Nat.decEq i k with
  | isTrue e => exact absurd (e ▸ h) (Nat.lt_irrefl k)
  | isFalse _ => rfl

theorem ext_eq (s : Nat → Nat) (k v : Nat) : ext s k v k = v := by
  unfold ext
  cases Nat.decEq k k with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

variable (K : Classical') (B Q : Node → Prop)
  (locB : ∀ α β n, Agree α β n → B (α, n) → B (β, n))
  (bar : ∀ α : Nat → Nat, ∃ n, B (α, n))
  (sub : ∀ s, B s → Q s)
  (ind : ∀ s : Node, (∀ v, Q (ext s.1 s.2 v, s.2 + 1)) → Q s)

include K ind in
theorem child (s : Node) (h : ¬ Q s) : ∃ v, ¬ Q (ext s.1 s.2 v, s.2 + 1) :=
  dne K _ (fun hn => h (ind s (fun v => dne K _ (fun hq => hn ⟨v, hq⟩))))

/-- the path through ¬Q nodes, carried with its invariant -/
def path (h0 : ¬ Q (fun _ => 0, 0)) : (k : Nat) → {s : Nat → Nat // ¬ Q (s, k)}
  | 0 => ⟨fun _ => 0, h0⟩
  | k + 1 =>
    let p := path h0 k
    ⟨ext p.1 k (K.ch (fun v => ¬ Q (ext p.1 k v, k + 1)) (child K Q ind (p.1, k) p.2)),
     K.ch_spec (fun v => ¬ Q (ext p.1 k v, k + 1)) (child K Q ind (p.1, k) p.2)⟩

def branch (h0 : ¬ Q (fun _ => 0, 0)) (i : Nat) : Nat := (path K Q ind h0 (i + 1)).1 i

theorem stable (h0 : ¬ Q (fun _ => 0, 0)) : ∀ k i, i < k → (path K Q ind h0 k).1 i = branch K Q ind h0 i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, h => by
    cases Nat.lt_or_ge i k with
    | inl hl =>
      show ext (path K Q ind h0 k).1 k _ i = _
      rw [ext_lt _ k _ i hl]
      exact stable h0 k i hl
    | inr hg =>
      have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst e
      rfl

include K locB bar sub ind in
/-- bar induction -/
theorem bar_induction : Q (fun _ => 0, 0) := by
  refine dne K _ (fun h0 => ?_)
  match bar (branch K Q ind h0) with
  | ⟨n, hb⟩ =>
    have hq := sub _ (locB _ (path K Q ind h0 n).1 n (fun i hi => (stable K Q ind h0 n i hi).symm) hb)
    exact (path K Q ind h0 n).2 hq

end BI

end Found

#print axioms Found.BI.bar_induction
#print axioms Found.BI.ext_lt
#print axioms Found.BI.ext_eq
#print axioms Found.BI.child
#print axioms Found.BI.stable
