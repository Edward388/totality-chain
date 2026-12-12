/-
  lang/UnitCirc2 — T49 (O3') (iii), step 2: **integers whose squares sum to 1 are a signed unit vector**.
    nsq, sq_cast     Σ |c_i|² in ℕ, and its cast is Σ c_i²
    abs0, abs1       |c| = 0 ⇒ c = 0;  |c| = 1 ⇒ c = ±1
    nat_sq0, nat_sq1 m² + R = 0 ⇒ m = 0, R = 0;  m² + R = 1 ⇒ (m = 1, R = 0) or (m = 0, R = 1)
    zeros, one_hot   Σ c_i² = 0 ⇒ all c_i = 0;  Σ c_i² = 1 ⇒ exactly one c_i = ±1, the rest 0
  With UnitCirc1 (Σ (ℓa_i − s)² = ℓ² − ℓ, b_i = ℓc_i + ε) this gives u ≡ ±σ^k (mod N) for u·ū = 1.
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.UnitCirc1
import lib.Semi

namespace UnitCirc2

open UnitCirc1

def nsq : List Int → Nat
  | [] => 0
  | x :: xs => Int.natAbs x * Int.natAbs x + nsq xs

theorem sq_cast : ∀ l, Int.ofNat (nsq l) = sq l
  | [] => rfl
  | x :: xs => by
    show Int.ofNat (Int.natAbs x * Int.natAbs x + nsq xs) = x * x + sq xs
    rw [← sq_cast xs, ← (Int.natAbs_mul_self : Int.ofNat (Int.natAbs x * Int.natAbs x) = x * x)] <;> rfl

theorem abs0 : ∀ c : Int, Int.natAbs c = 0 → c = 0
  | Int.ofNat n, h => by
    have : n = 0 := h
    rw [this] <;> rfl
  | Int.negSucc n, h => Nat.noConfusion h

theorem abs1 : ∀ c : Int, Int.natAbs c = 1 → c = 1 ∨ c = -1
  | Int.ofNat n, h => by
    have : n = 1 := h
    rw [this]; exact Or.inl rfl
  | Int.negSucc n, h => by
    have : n + 1 = 1 := h
    have hn : n = 0 := Nat.succ.inj this
    rw [hn]; exact Or.inr rfl

theorem nat_sq0 (m R : Nat) (h : m * m + R = 0) : m = 0 ∧ R = 0 := by
  cases m with
  | zero =>
    have e : 0 * 0 + R = R := by lib_nat
    exact ⟨rfl, e.symm.trans h⟩
  | succ m =>
    have e : (m + 1) * (m + 1) + R = (m * m + 2 * m + R) + 1 := by lib_nat
    exact Nat.noConfusion (e.symm.trans h)

theorem nat_sq1 (m R : Nat) (h : m * m + R = 1) : (m = 1 ∧ R = 0) ∨ (m = 0 ∧ R = 1) := by
  cases m with
  | zero =>
    have e : 0 * 0 + R = R := by lib_nat
    exact Or.inr ⟨rfl, e.symm.trans h⟩
  | succ m =>
    cases m with
    | zero =>
      have e : (0 + 1) * (0 + 1) + R = R + 1 := by lib_nat
      exact Or.inl ⟨rfl, Nat.succ.inj ((e.symm.trans h))⟩
    | succ m =>
      have e : (m + 1 + 1) * (m + 1 + 1) + R = (m * m + 4 * m + R + 3) + 1 := by lib_nat
      have h2 : m * m + 4 * m + R + 3 = 0 := Nat.succ.inj (e.symm.trans h)
      exact Nat.noConfusion h2

def Zeros : List Int → Prop
  | [] => True
  | x :: xs => x = 0 ∧ Zeros xs

def OneHot : List Int → Prop
  | [] => False
  | x :: xs => ((x = 1 ∨ x = -1) ∧ Zeros xs) ∨ (x = 0 ∧ OneHot xs)

theorem zeros_n : ∀ l, nsq l = 0 → Zeros l
  | [], _ => trivial
  | x :: xs, h => by
    obtain ⟨h1, h2⟩ := nat_sq0 _ _ h
    exact ⟨abs0 x h1, zeros_n xs h2⟩

theorem one_hot_n : ∀ l, nsq l = 1 → OneHot l
  | [], h => Nat.noConfusion h
  | x :: xs, h => by
    cases nat_sq1 _ _ h with
    | inl h' => exact Or.inl ⟨abs1 x h'.1, zeros_n xs h'.2⟩
    | inr h' => exact Or.inr ⟨abs0 x h'.1, one_hot_n xs h'.2⟩

/-- **Σ c_i² = 1 ⇒ exactly one c_i = ±1 and all others 0**. -/
theorem one_hot (l : List Int) (h : sq l = 1) : OneHot l :=
  one_hot_n l (Int.ofNat.inj ((sq_cast l).trans h))

end UnitCirc2

#print axioms UnitCirc2.sq_cast
#print axioms UnitCirc2.abs0
#print axioms UnitCirc2.abs1
#print axioms UnitCirc2.nat_sq0
#print axioms UnitCirc2.nat_sq1
#print axioms UnitCirc2.zeros_n
#print axioms UnitCirc2.one_hot_n
#print axioms UnitCirc2.one_hot
