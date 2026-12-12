/-
  lang/BinRed — T51 / G4 (b1) at all n, tool (sw2a, first layer of the Hermite induction):
  **Lagrange reduction: a positive binary form a x² + b xy + c y² with 4ac − b² = D (a ≥ 1) takes a value v at some
  (x, y) ≠ (0, 0) with 3 v² ≤ D.**
  Proof by reduction with fuel a: shift b into [−a, a] (x ↦ x − t y), then either a ≤ c′ (reduced: 3a² ≤ D) or
  swap to (c′, −b′, a) with c′ < a.
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.ResP
import lang.GaussEuclid

namespace BinRed

/-- the binary form. -/
def f (a : Nat) (b : Int) (c : Nat) (x y : Int) : Int := (a : Int) * x * x + b * x * y + (c : Int) * y * y

/-- the conclusion: a nonzero vector with a small value. -/
def Good (a : Nat) (b : Int) (c : Nat) (D : Nat) : Prop :=
  ∃ x y : Int, ¬(x = 0 ∧ y = 0) ∧ ∃ v : Nat, (v : Int) = f a b c x y ∧ 3 * v * v ≤ D

/-- a positive multiple of a negative integer is not a natural number. -/
theorem neg_ne (m k z : Nat) : ((m + 1 : Nat) : Int) * Int.negSucc k ≠ (z : Int) := by
  have e : (m + 1) * (k + 1) = (m * k + m + k) + 1 := by lib_nat
  show Int.negOfNat ((m + 1) * (k + 1)) ≠ Int.ofNat z
  rw [e]
  exact fun h => Int.noConfusion h

/-- squares of integers are squares of naturals. -/
theorem sq_nat (b : Int) : ∃ β : Nat, b * b = ((β * β : Nat) : Int) :=
  match b with
  | Int.ofNat u => ⟨u, rfl⟩
  | Int.negSucc u => ⟨u + 1, rfl⟩

theorem one_ne : ¬((1 : Int) = 0 ∧ (0 : Int) = 0) :=
  fun h => Nat.noConfusion (Int.ofNat.inj (show Int.ofNat 1 = Int.ofNat 0 from h.1))

/-- one reduction step, given the shifted middle coefficient b′ = b − 2 a t with |b′| ≤ a. -/
theorem step (a0 c : Nat) (b b' t : Int) (β D : Nat) (hb : b = b' + 2 * ((a0 + 1 : Nat) : Int) * t)
    (hβ : b' * b' = ((β * β : Nat) : Int)) (hβa : β ≤ a0 + 1)
    (hE : 4 * ((a0 + 1 : Nat) : Int) * (c : Int) = b * b + (D : Int))
    (IH : ∀ c0 : Nat, c0 + 1 ≤ a0 → ∀ b'' : Int,
      4 * ((c0 + 1 : Nat) : Int) * ((a0 + 1 : Nat) : Int) = b'' * b'' + (D : Int) → Good (c0 + 1) b'' (a0 + 1) D) :
    Good (a0 + 1) b c D := by
  have hD : (D : Int) = 4 * ((a0 + 1 : Nat) : Int) * (c : Int) - b * b := by rw [hE]; lib_int
  have key : 4 * ((a0 + 1 : Nat) : Int) * (((a0 + 1 : Nat) : Int) * t * t - b * t + (c : Int)) = b' * b' + (D : Int) := by
    rw [hD, hb]; lib_int
  have e1 : ((4 * a0 + 3 + 1 : Nat) : Int) = 4 * ((a0 + 1 : Nat) : Int) :=
    (congrArg (fun n : Nat => (n : Int)) (show 4 * a0 + 3 + 1 = 4 * (a0 + 1) by lib_nat)).trans rfl
  have e2 : (((β * β + D) : Nat) : Int) = ((β * β : Nat) : Int) + (D : Int) := rfl
  generalize hc : ((a0 + 1 : Nat) : Int) * t * t - b * t + (c : Int) = c' at key
  rw [hβ, ← e2, ← e1] at key
  match c', key, hc with
  | Int.negSucc k, key, _ => exact (neg_ne (4 * a0 + 3) k (β * β + D) key).elim
  | Int.ofNat c2, key, hc =>
    have keyN : (4 * a0 + 3 + 1) * c2 = β * β + D :=
      Int.ofNat.inj (show Int.ofNat ((4 * a0 + 3 + 1) * c2) = Int.ofNat (β * β + D) from key)
    match Nat.decLe (a0 + 1) c2 with
    | isTrue hac =>
      refine ⟨1, 0, one_ne, a0 + 1, by unfold f; lib_int, ?_⟩
      have s1 : β * β ≤ (a0 + 1) * (a0 + 1) := Nat.mul_le_mul hβa hβa
      have s2 : (4 * a0 + 3 + 1) * (a0 + 1) ≤ (4 * a0 + 3 + 1) * c2 := Nat.mul_le_mul_left _ hac
      have s3 : 3 * (a0 + 1) * (a0 + 1) + β * β ≤ 3 * (a0 + 1) * (a0 + 1) + (a0 + 1) * (a0 + 1) := Nat.add_le_add_left s1 _
      have s4 : 3 * (a0 + 1) * (a0 + 1) + (a0 + 1) * (a0 + 1) = (4 * a0 + 3 + 1) * (a0 + 1) := by lib_nat
      have s5 : 3 * (a0 + 1) * (a0 + 1) + β * β ≤ D + β * β := by
        rw [s4] at s3
        have s6 : D + β * β = (4 * a0 + 3 + 1) * c2 := by rw [keyN]; lib_nat
        rw [s6]
        exact Nat.le_trans s3 s2
      exact GaussEuclid.le_cancel _ _ _ s5
    | isFalse hnot =>
      have hlt : c2 ≤ a0 := Nat.le_of_lt_succ (Nat.gt_of_not_le hnot)
      match c2, hlt, keyN, hc with
      | 0, _, _, hc =>
        refine ⟨-t, 1, fun h => Nat.noConfusion (Int.ofNat.inj (show Int.ofNat 1 = Int.ofNat 0 from h.2)), 0, ?_,
          Nat.zero_le D⟩
        have h0 : f (a0 + 1) b c (-t) 1 = ((a0 + 1 : Nat) : Int) * t * t - b * t + (c : Int) := by unfold f; lib_int
        exact (h0.trans hc).symm
      | c0 + 1, hle, keyN, hc =>
        have hc' : ((a0 + 1 : Nat) : Int) * t * t - b * t + (c : Int) = ((c0 + 1 : Nat) : Int) := hc
        have hI : 4 * ((c0 + 1 : Nat) : Int) * ((a0 + 1 : Nat) : Int) = (-b') * (-b') + (D : Int) := by
          have kI : (((4 * a0 + 3 + 1) * (c0 + 1) : Nat) : Int) = (((β * β + D) : Nat) : Int) := congrArg _ keyN
          have l1 : (((4 * a0 + 3 + 1) * (c0 + 1) : Nat) : Int) = 4 * ((c0 + 1 : Nat) : Int) * ((a0 + 1 : Nat) : Int) := by
            show ((4 * a0 + 3 + 1 : Nat) : Int) * ((c0 + 1 : Nat) : Int) = _
            rw [e1]; lib_int
          rw [← l1, kI, e2, ← hβ]; lib_int
        match IH c0 hle (-b') hI with
        | ⟨x, y, hnz, v, hv, h3⟩ =>
          refine ⟨-y - t * x, x, ?_, v, ?_, h3⟩
          · intro h
            apply hnz
            refine ⟨h.2, ?_⟩
            have hy : y = -(-y - t * x) - t * x := by lib_int
            rw [hy, h.1, h.2]; lib_int
          · rw [hv]
            have hcc : (c : Int) = ((c0 + 1 : Nat) : Int) - ((a0 + 1 : Nat) : Int) * t * t + b * t := by
              rw [← hc']; lib_int
            unfold f
            rw [hcc, hb]
            lib_int

/-- **Lagrange: 3 v² ≤ D for some nonzero (x, y).** -/
theorem cancel_l : ∀ n x y : Nat, n + x = n + y → x = y
  | 0, x, y, h => by
    rw [show 0 + x = x by lib_nat, show 0 + y = y by lib_nat] at h
    exact h
  | n + 1, x, y, h => cancel_l n x y (Nat.succ.inj
      (show n + x + 1 = n + y + 1 by
        rw [show n + x + 1 = n + 1 + x by lib_nat, show n + y + 1 = n + 1 + y by lib_nat]; exact h))

theorem gt_of_not_le' {n m : Nat} (h : ¬ n ≤ m) : m < n :=
  match Nat.lt_or_ge m n with
  | Or.inl h' => h'
  | Or.inr h' => absurd h' h

theorem red : ∀ N a0 c : Nat, ∀ b : Int, ∀ D : Nat, a0 + 1 ≤ N →
    4 * ((a0 + 1 : Nat) : Int) * (c : Int) = b * b + (D : Int) → Good (a0 + 1) b c D
  | 0, a0, _, _, _, hN, _ => (Nat.not_succ_le_zero a0 hN).elim
  | N + 1, a0, c, b, D, hN, hE => by
    have IH : ∀ c0 : Nat, c0 + 1 ≤ a0 → ∀ b'' : Int,
        4 * ((c0 + 1 : Nat) : Int) * ((a0 + 1 : Nat) : Int) = b'' * b'' + (D : Int) → Good (c0 + 1) b'' (a0 + 1) D :=
      fun c0 hc0 b'' h => red N c0 (a0 + 1) b'' D (Nat.le_trans hc0 (Nat.le_of_succ_le_succ hN)) h
    have hs := ResP.rs_spec (2 * a0 + 1) b
    have hr := ResP.rs_le (2 * a0 + 1) b
    generalize ResP.rs (2 * a0 + 1) b = r at hs hr
    generalize ResP.qt (2 * a0 + 1) b = q at hs
    have e2a : (((2 * a0 + 1 + 1 : Nat) : Int)) = 2 * ((a0 + 1 : Nat) : Int) :=
      (congrArg (fun n : Nat => (n : Int)) (show 2 * a0 + 1 + 1 = 2 * (a0 + 1) by lib_nat)).trans rfl
    rw [e2a] at hs
    match Nat.decLe r (a0 + 1) with
    | isTrue hra =>
      exact step a0 c b (r : Int) q r D hs rfl hra hE IH
    | isFalse hra =>
      match Nat.le.dest (gt_of_not_le' hra), Nat.le.dest hr with
      | ⟨s, hs1⟩, ⟨k, hk⟩ =>
        have hs1' : a0 + 1 + 1 + s = r := hs1
        have hrk : (r : Int) + ((k + 1 : Nat) : Int) = 2 * ((a0 + 1 : Nat) : Int) := by
          have e0 : r + (k + 1) = r + k + 1 := rfl
          have : r + (k + 1) = 2 * (a0 + 1) := by rw [e0, hk]; lib_nat
          exact (congrArg (fun n : Nat => (n : Int)) this).trans rfl
        have hka : k + 1 ≤ a0 + 1 := by
          have h2 : a0 + 1 + 1 + s + k = 2 * a0 + 1 := by rw [hs1']; exact hk
          have h3 : a0 + 1 + (k + 1 + s) = a0 + 1 + a0 :=
            calc a0 + 1 + (k + 1 + s) = a0 + 1 + 1 + s + k := by lib_nat
              _ = 2 * a0 + 1 := h2
              _ = a0 + 1 + a0 := by lib_nat
          exact Nat.le_succ_of_le (Nat.le.intro (cancel_l _ _ _ h3))
        refine step a0 c b (Int.negSucc k) (q + 1) (k + 1) D ?_ rfl hka hE IH
        rw [hs]
        have hn : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [hn]
        have hr' : (r : Int) = 2 * ((a0 + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) := by rw [← hrk]; lib_int
        rw [hr']
        lib_int

end BinRed

#print axioms BinRed.f
#print axioms BinRed.Good
#print axioms BinRed.neg_ne
#print axioms BinRed.sq_nat
#print axioms BinRed.one_ne
#print axioms BinRed.step
#print axioms BinRed.cancel_l
#print axioms BinRed.gt_of_not_le'
#print axioms BinRed.red
