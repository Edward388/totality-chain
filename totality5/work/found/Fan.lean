/-
  T197 line. found/Fan — the fan theorem, in the classical point
  (found/ClassicalPoint), by König's lemma: a bar on the binary fan
  (every infinite binary sequence meets it at some depth, and membership
  at depth n depends only on the first n bits) is uniform: one depth bounds
  every sequence.  Constructively (Brouwer) this is an axiom of the
  intuitionistic point (T197); here it is a theorem of the classical point.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ClassicalPoint

namespace Found

namespace Fan

open CP

variable (K : Classical') (B : (Nat → Bool) → Nat → Prop)
  (loc : ∀ α β n, (∀ i, i < n → α i = β i) → B α n → B β n)

def Agree (α β : Nat → Bool) (k : Nat) : Prop := ∀ i, i < k → α i = β i

/-- s is good at depth k: its first k bits extend arbitrarily far avoiding the bar -/
def Good (s : Nat → Bool) (k : Nat) : Prop :=
  ∀ N, ∃ β, Agree s β k ∧ ∀ n, n ≤ k + N → ¬ B β n

def upd (s : Nat → Bool) (k : Nat) (c : Bool) : Nat → Bool := fun i =>
  match Nat.decEq i k with
  | .isTrue _ => c
  | .isFalse _ => s i

theorem upd_lt (s : Nat → Bool) (k : Nat) (c : Bool) (i : Nat) (h : i < k) : upd s k c i = s i := by
  unfold upd
  cases Nat.decEq i k with
  | isTrue e => exact absurd (e ▸ h) (Nat.lt_irrefl k)
  | isFalse _ => rfl

theorem upd_eq (s : Nat → Bool) (k : Nat) (c : Bool) : upd s k c k = c := by
  unfold upd
  cases Nat.decEq k k with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

include K in
/-- one of the two children of a good node is good -/
theorem child (s : Nat → Bool) (k : Nat) (hs : Good B s k) : ∃ c, Good B (upd s k c) (k + 1) := by
  refine dne K _ (fun hno => ?_)
  have nb : ∀ c, ¬ Good B (upd s k c) (k + 1) := fun c h => hno ⟨c, h⟩
  have bad : ∀ c, ∃ N, ∀ β, Agree (upd s k c) β (k + 1) → ∃ n, n ≤ k + 1 + N ∧ B β n := fun c =>
    dne K _ (fun hn => nb c (fun N => dne K _ (fun hno2 =>
      hn ⟨N, fun β hβ => dne K _ (fun hno3 => hno2 ⟨β, hβ, fun n hn' hb => hno3 ⟨n, hn', hb⟩⟩)⟩)))
  match bad false, bad true with
  | ⟨N0, h0⟩, ⟨N1, h1⟩ =>
    match hs (N0 + N1 + 1) with
    | ⟨β, hβ, hav⟩ =>
      have hext : Agree (upd s k (β k)) β (k + 1) := fun i hi => by
        cases Nat.lt_or_ge i k with
        | inl hl => rw [upd_lt s k _ i hl]; exact hβ i hl
        | inr hg =>
          have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
          rw [e, upd_eq]
      have hk : ∀ c, β k = c → ∃ n, n ≤ k + 1 + (N0 + N1) ∧ B β n := fun c e => by
        cases c with
        | false =>
          match h0 β (e ▸ hext) with
          | ⟨n, hn, hb⟩ => exact ⟨n, Nat.le_trans hn (Nat.add_le_add_left (Nat.le_add_right _ _) _), hb⟩
        | true =>
          match h1 β (e ▸ hext) with
          | ⟨n, hn, hb⟩ => exact ⟨n, Nat.le_trans hn (Nat.add_le_add_left (Nat.le_add_left _ _) _), hb⟩
      match hk (β k) rfl with
      | ⟨n, hn, hb⟩ => exact hav n (by
          have : k + 1 + (N0 + N1) = k + (N0 + N1 + 1) := by
            rw [Nat.add_right_comm k 1, Nat.add_assoc k (N0 + N1) 1]
          rw [← this]; exact hn) hb

/-- the branch through good nodes (König's lemma), by recursion with the
  goodness invariant carried along -/
def approx (h0 : Good B (fun _ => false) 0) : (k : Nat) → {s : Nat → Bool // Good B s k}
  | 0 => ⟨fun _ => false, h0⟩
  | k + 1 =>
    let p := approx h0 k
    ⟨upd p.1 k (K.ch (fun c => Good B (upd p.1 k c) (k + 1)) (child K B p.1 k p.2)),
     K.ch_spec (fun c => Good B (upd p.1 k c) (k + 1)) (child K B p.1 k p.2)⟩

def branch (h0 : Good B (fun _ => false) 0) (i : Nat) : Bool := (approx K B h0 (i + 1)).1 i

theorem approx_stable (h0 : Good B (fun _ => false) 0) :
    ∀ k i, i < k → (approx K B h0 k).1 i = branch K B h0 i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, h => by
    cases Nat.lt_or_ge i k with
    | inl hl =>
      show upd (approx K B h0 k).1 k _ i = _
      rw [upd_lt _ k _ i hl]
      exact approx_stable h0 k i hl
    | inr hg =>
      have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst e
      rfl

include loc in
/-- the branch never meets the bar -/
theorem branch_avoids (h0 : Good B (fun _ => false) 0) (n : Nat) : ¬ B (branch K B h0) n := fun hb =>
  match (approx K B h0 n).2 0 with
  | ⟨β, hβ, hav⟩ => hav n (Nat.le_refl _) (loc _ β n (fun i hi => by
      rw [← approx_stable K B h0 n i hi]; exact hβ i hi) hb)

include K loc in
/-- the fan theorem: a bar on the binary fan is uniform -/
theorem fan (bar : ∀ α, ∃ n, B α n) : ∃ N, ∀ α, ∃ n, n ≤ N ∧ B α n := by
  refine dne K _ (fun hno => ?_)
  have h0 : Good B (fun _ => false) 0 := fun N => dne K _ (fun hn => hno ⟨N, fun α => dne K _ (fun hα =>
    hn ⟨α, fun _ hi => absurd hi (Nat.not_lt_zero _), fun n hle hb => hα ⟨n, by rw [Nat.zero_add] at hle; exact hle, hb⟩⟩)⟩)
  match bar (branch K B h0) with
  | ⟨n, hb⟩ => exact branch_avoids K B loc h0 n hb

end Fan

end Found

#print axioms Found.Fan.child
#print axioms Found.Fan.branch_avoids
#print axioms Found.Fan.fan
#print axioms Found.Fan.upd_lt
#print axioms Found.Fan.upd_eq
#print axioms Found.Fan.approx_stable
