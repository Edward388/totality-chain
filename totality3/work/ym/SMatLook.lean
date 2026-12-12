/-
  ym/SMatLook — T45C-g7a step 2: the substitution sMat N A of stmt/clay/GaugeGrp sends the coordinate variables of the
  entry (i, j) (i, j < N) to the entries of A.
    mem_pairs_lt   (i, j) ∈ pairs N ⇒ i, j < N
    dm_inj         i·N + j = i'·N + j' with j, j' < N ⇒ i = i', j = j'
    dbl_inj, dbl_ne  2a = 2b ⇒ a = b;  2a ≠ 2b + 1
    look_re, look_im  sMat N A (2(iN+j)) = (A i j).1,  sMat N A (2(iN+j)+1) = (A i j).2
    look_ext        the value of sMat N A v depends only on the values of the entries of A
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.PlaqUnit

namespace SMatLook

theorem sne (m : Nat) : m + 1 ≠ 0 := fun e => Nat.noConfusion e


open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem

/-! ## membership -/

theorem mem_app_inv {α : Type} {b : α} : ∀ (l1 l2 : List α), b ∈ l1 ++ l2 → b ∈ l1 ∨ b ∈ l2
  | [], _, h => Or.inr h
  | _ :: l1, l2, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_inv l1 l2 h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem mem_fm_inv {α β : Type} (f : α → List β) {b : β} : ∀ (l : List α), b ∈ l.flatMap f → ∃ a, a ∈ l ∧ b ∈ f a
  | [], h => nomatch h
  | x :: l, h => by
    have h' : b ∈ f x ++ l.flatMap f := h
    cases mem_app_inv _ _ h' with
    | inl h1 => exact ⟨x, List.Mem.head _, h1⟩
    | inr h2 =>
      obtain ⟨a, ha, hb⟩ := mem_fm_inv f l h2
      exact ⟨a, List.Mem.tail _ ha, hb⟩

theorem mem_mp_inv {α β : Type} (g : α → β) {b : β} : ∀ (l : List α), b ∈ l.map g → ∃ a, a ∈ l ∧ b = g a
  | [], h => nomatch h
  | x :: l, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨a, ha, hb⟩ := mem_mp_inv g l h'
      exact ⟨a, List.Mem.tail _ ha, hb⟩

theorem mem_rngL_lt : ∀ (n i : Nat), i ∈ ExpCoef.rngL n → i < n
  | 0, _, h => nomatch h
  | n + 1, i, h => by
    have h' : i ∈ ExpCoef.rngL n ++ [n] := h
    cases mem_app_inv _ _ h' with
    | inl h1 => exact Nat.lt_succ_of_lt (mem_rngL_lt n i h1)
    | inr h2 =>
      cases h2 with
      | head => exact Nat.lt_succ_self _
      | tail _ h3 => exact nomatch h3

theorem mem_range_lt (n i : Nat) (h : i ∈ List.range n) : i < n := by
  rw [ExpCoef.range_eq] at h; exact mem_rngL_lt n i h

theorem mem_pairs_lt (N : Nat) (p : Nat × Nat) (h : p ∈ pairs N) : p.1 < N ∧ p.2 < N := by
  obtain ⟨i, hi, hp⟩ := mem_fm_inv (fun i => (List.range N).map (fun j => (i, j))) (List.range N) h
  obtain ⟨j, hj, e⟩ := mem_mp_inv (fun j => (i, j)) (List.range N) hp
  rw [e]
  exact ⟨mem_range_lt N i hi, mem_range_lt N j hj⟩

/-! ## injectivity of the coordinate code -/

theorem add_rc {a b : Nat} : ∀ k : Nat, a + k = b + k → a = b
  | 0, e => e
  | k + 1, e => add_rc k (Nat.succ.inj e)

theorem big_ne (N i' j j' : Nat) (hj : j < N) (e : j = (i' + 1) * N + j') : False := by
  rw [HaarGenP.succ_mul'] at e
  have h1 : N ≤ i' * N + N + j' := by lib_nat_le
  rw [← e] at h1
  exact Nat.lt_irrefl j (Nat.lt_of_lt_of_le hj h1)

theorem swap_last (x N j : Nat) : x + N + j = x + j + N := by
  rw [Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc]

theorem dm_inj (N : Nat) (j j' : Nat) (hj : j < N) (hj' : j' < N) :
    ∀ (i i' : Nat), i * N + j = i' * N + j' → i = i' ∧ j = j' := by
  intro i
  induction i with
  | zero =>
    intro i' e
    cases i' with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add] at e
      exact ⟨rfl, e⟩
    | succ i' =>
      rw [Nat.zero_mul, Nat.zero_add] at e
      exact (big_ne N i' j j' hj e).elim
  | succ i ih =>
    intro i' e
    cases i' with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add] at e
      exact (big_ne N i j' j hj' e.symm).elim
    | succ i' =>
      rw [HaarGenP.succ_mul' i N, HaarGenP.succ_mul' i' N, swap_last (i * N), swap_last (i' * N)] at e
      obtain ⟨a, b⟩ := ih i' (add_rc N e)
      exact ⟨congrArg Nat.succ a, b⟩

theorem dbl_inj (a : Nat) : ∀ b : Nat, 2 * a = 2 * b → a = b := by
  induction a with
  | zero =>
    intro b e
    cases b with
    | zero => rfl
    | succ b =>
      have e' : 0 = (2 * b + 1) + 1 := e
      exact absurd e'.symm (sne _)
  | succ a ih =>
    intro b e
    cases b with
    | zero =>
      have e' : (2 * a + 1) + 1 = 0 := e
      exact absurd e' (sne _)
    | succ b =>
      have e' : (2 * a + 1) + 1 = (2 * b + 1) + 1 := e
      exact congrArg Nat.succ (ih b (Nat.succ.inj (Nat.succ.inj e')))

theorem dbl_ne (a : Nat) : ∀ b : Nat, 2 * a ≠ 2 * b + 1 := by
  induction a with
  | zero =>
    intro b e
    have e' : 0 = 2 * b + 1 := e
    exact absurd e'.symm (sne _)
  | succ a ih =>
    intro b e
    cases b with
    | zero =>
      have e' : (2 * a + 1) + 1 = 0 + 1 := e
      exact absurd (Nat.succ.inj e') (sne _)
    | succ b =>
      have e' : (2 * a + 1) + 1 = (2 * b + 1 + 1) + 1 := e
      exact ih b (Nat.succ.inj (Nat.succ.inj e'))

theorem code_inj (N : Nat) (i j i' j' : Nat) (hj : j < N) (hj' : j' < N) (e : 2 * (i * N + j) = 2 * (i' * N + j')) :
    (i', j') = (i, j) := by
  obtain ⟨a, b⟩ := dm_inj N j j' hj hj' i i' (dbl_inj _ _ e)
  rw [a, b]

/-! ## the lookup -/

theorem beq_t {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

theorem beq_f {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem look_gen (N : Nat) (A : CM) (i j : Nat) (hj : j < N) :
    ∀ L : List (Nat × Nat), (∀ p, p ∈ L → p.2 < N) → (i, j) ∈ L →
      lookupS N A (2 * (i * N + j)) L = (A i j).1 ∧ lookupS N A (2 * (i * N + j) + 1) L = (A i j).2
  | [], _, h => nomatch h
  | (a, b) :: L, hL, hm => by
    have hb : b < N := hL (a, b) (List.Mem.head _)
    have hL' : ∀ p, p ∈ L → p.2 < N := fun p hp => hL p (List.Mem.tail _ hp)
    cases e1 : Nat.beq (2 * (i * N + j)) (2 * (a * N + b)) with
    | true =>
      obtain ⟨ha, hb'⟩ := Prod.mk.inj (code_inj N i j a b hj hb (beq_t e1))
      rw [ha, hb']
      constructor
      · show cond (Nat.beq (2 * (i * N + j)) (2 * (i * N + j))) _ _ = _
        rw [PlaqAlg.beq_refl']; rfl
      · show cond (Nat.beq (2 * (i * N + j) + 1) (2 * (i * N + j))) _
            (cond (Nat.beq (2 * (i * N + j) + 1) (2 * (i * N + j) + 1)) _ _) = _
        have n1 : Nat.beq (2 * (i * N + j) + 1) (2 * (i * N + j)) = false :=
          beq_f (Nat.succ_ne_self _)
        rw [n1, PlaqAlg.beq_refl']; rfl
    | false =>
      have hne : (a, b) ≠ (i, j) := fun e => by
        obtain ⟨ha, hb'⟩ := Prod.mk.inj e
        rw [ha, hb', PlaqAlg.beq_refl'] at e1; exact Bool.noConfusion e1
      have hm' : (i, j) ∈ L := by
        cases hm with
        | head => exact absurd rfl hne
        | tail _ h => exact h
      obtain ⟨r1, r2⟩ := look_gen N A i j hj L hL' hm'
      have f2 : Nat.beq (2 * (i * N + j)) (2 * (a * N + b) + 1) = false :=
        beq_f (dbl_ne _ _)
      have f3 : Nat.beq (2 * (i * N + j) + 1) (2 * (a * N + b)) = false :=
        beq_f (fun e => dbl_ne _ _ e.symm)
      have f4 : Nat.beq (2 * (i * N + j) + 1) (2 * (a * N + b) + 1) = false :=
        beq_f (fun e => by
          have e' := Nat.succ.inj e
          rw [e'] at e1; rw [PlaqAlg.beq_refl'] at e1; exact Bool.noConfusion e1)
      constructor
      · show cond (Nat.beq (2 * (i * N + j)) (2 * (a * N + b))) _
            (cond (Nat.beq (2 * (i * N + j)) (2 * (a * N + b) + 1)) _ _) = _
        rw [e1, f2]; exact r1
      · show cond (Nat.beq (2 * (i * N + j) + 1) (2 * (a * N + b))) _
            (cond (Nat.beq (2 * (i * N + j) + 1) (2 * (a * N + b) + 1)) _ _) = _
        rw [f3, f4]; exact r2

/-- **the real part of the entry (i, j)** -/
theorem look_re (N : Nat) (A : CM) (i j : Nat) (hi : i < N) (hj : j < N) :
    sMat N A (2 * (i * N + j)) = (A i j).1 :=
  (look_gen N A i j hj (pairs N) (fun p hp => (mem_pairs_lt N p hp).2) (PlaqUnit.mem_pairs N i j hi hj)).1

/-- **the imaginary part of the entry (i, j)** -/
theorem look_im (N : Nat) (A : CM) (i j : Nat) (hi : i < N) (hj : j < N) :
    sMat N A (2 * (i * N + j) + 1) = (A i j).2 :=
  (look_gen N A i j hj (pairs N) (fun p hp => (mem_pairs_lt N p hp).2) (PlaqUnit.mem_pairs N i j hi hj)).2

theorem look_ext_gen (N : Nat) (A A' : CM) (ρ ρ' : Nat → Q) (v : Nat) :
    ∀ L : List (Nat × Nat), (∀ p, p ∈ L → evP ρ (A p.1 p.2).1 = evP ρ' (A' p.1 p.2).1 ∧
      evP ρ (A p.1 p.2).2 = evP ρ' (A' p.1 p.2).2) →
      evP ρ (lookupS N A v L) = evP ρ' (lookupS N A' v L)
  | [], _ => rfl
  | (a, b) :: L, h => by
    obtain ⟨h1, h2⟩ := h (a, b) (List.Mem.head _)
    have ih := look_ext_gen N A A' ρ ρ' v L (fun p hp => h p (List.Mem.tail _ hp))
    show evP ρ (cond (Nat.beq v (2 * (a * N + b))) (A a b).1 (cond (Nat.beq v (2 * (a * N + b) + 1)) (A a b).2 _)) =
      evP ρ' (cond (Nat.beq v (2 * (a * N + b))) (A' a b).1 (cond (Nat.beq v (2 * (a * N + b) + 1)) (A' a b).2 _))
    cases Nat.beq v (2 * (a * N + b)) with
    | true => exact h1
    | false =>
      cases Nat.beq v (2 * (a * N + b) + 1) with
      | true => exact h2
      | false => exact ih

/-- **the value of sMat N A v depends only on the values of the entries (i, j < N) of A** -/
theorem look_ext (N : Nat) (A A' : CM) (ρ ρ' : Nat → Q)
    (h : ∀ i j, i < N → j < N → evP ρ (A i j).1 = evP ρ' (A' i j).1 ∧ evP ρ (A i j).2 = evP ρ' (A' i j).2) (v : Nat) :
    evP ρ (sMat N A v) = evP ρ' (sMat N A' v) :=
  look_ext_gen N A A' ρ ρ' v (pairs N) (fun p hp => h p.1 p.2 (mem_pairs_lt N p hp).1 (mem_pairs_lt N p hp).2)

end SMatLook

#print axioms SMatLook.mem_pairs_lt
#print axioms SMatLook.add_rc
#print axioms SMatLook.big_ne
#print axioms SMatLook.swap_last
#print axioms SMatLook.dm_inj
#print axioms SMatLook.code_inj
#print axioms SMatLook.beq_f
#print axioms SMatLook.mem_app_inv
#print axioms SMatLook.mem_range_lt
#print axioms SMatLook.dbl_inj
#print axioms SMatLook.dbl_ne
#print axioms SMatLook.look_gen
#print axioms SMatLook.look_re
#print axioms SMatLook.look_im
#print axioms SMatLook.look_ext
