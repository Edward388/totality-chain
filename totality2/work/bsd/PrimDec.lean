/-
  bsd/PrimDec.lean — BSD goal BB-1q-5b-5b-1 (a decision procedure for primary Gaussian integers, the first step to
  the Hecke coefficient c(n) = sum of the primary alpha of norm n): a Boolean test primB u computed by Nat recursion
  (no Int.emod), and primB u = true exactly when u is primary (prim_iff).
    r4, r2              n mod 4 and n mod 2 by recursion
    r4_spec, r2_spec    n = 4 q + r4 n and n = 2 q + r2 n
    r4_mul, r2_mul      r4 (4 q) = 0 and r2 (2 q) = 0
    d4B, d2B            divisibility of an integer by 4 and by 2
    d4_iff, d2_iff      d4B x = true iff x = 4 w; d2B x = true iff x = 2 c
    primB, prim_iff     the test and its correctness
  Lean 4 core plus bsd/GaussPrimFac. Proofs by hand.
-/
import bsd.GaussPrimFac

namespace PrimDec
open LibInt

def r4 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | n + 4 => r4 n

def r2 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => r2 n

theorem r4_spec : ∀ n : Nat, ∃ q, n = 4 * q + r4 n
  | 0 => ⟨0, rfl⟩
  | 1 => ⟨0, rfl⟩
  | 2 => ⟨0, rfl⟩
  | 3 => ⟨0, rfl⟩
  | n + 4 => match r4_spec n with
    | ⟨q, e⟩ => ⟨q + 1, by
        show n + 4 = 4 * q + 4 + r4 n
        exact (congrArg (fun x => x + 4) e).trans (Nat.add_right_comm _ _ _)⟩

theorem r2_spec : ∀ n : Nat, ∃ q, n = 2 * q + r2 n
  | 0 => ⟨0, rfl⟩
  | 1 => ⟨0, rfl⟩
  | n + 2 => match r2_spec n with
    | ⟨q, e⟩ => ⟨q + 1, by
        show n + 2 = 2 * q + 2 + r2 n
        exact (congrArg (fun x => x + 2) e).trans (Nat.add_right_comm _ _ _)⟩

theorem r4_mul : ∀ q : Nat, r4 (4 * q) = 0
  | 0 => rfl
  | q + 1 => r4_mul q

theorem r2_mul : ∀ q : Nat, r2 (2 * q) = 0
  | 0 => rfl
  | q + 1 => r2_mul q

def d4B : Int → Bool
  | Int.ofNat n => Nat.beq (r4 n) 0
  | Int.negSucc n => Nat.beq (r4 (n + 1)) 0

def d2B : Int → Bool
  | Int.ofNat n => Nat.beq (r2 n) 0
  | Int.negSucc n => Nat.beq (r2 (n + 1)) 0

theorem beq_zero (m : Nat) (h : Nat.beq m 0 = true) : m = 0 := Nat.eq_of_beq_eq_true h

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem neg_of (n k : Nat) (h : Int.negSucc n = 4 * Int.negSucc k) : n + 1 = 4 * (k + 1) := by
  have e : Int.ofNat (n + 1) = Int.ofNat (4 * (k + 1)) := by
    have e1 : Int.ofNat (n + 1) = -(Int.negSucc n) := rfl
    have e2 : Int.ofNat (4 * (k + 1)) = -(4 * Int.negSucc k) := rfl
    rw [e1, e2, h]
  exact Int.ofNat.inj e

theorem neg_of2 (n k : Nat) (h : Int.negSucc n = 2 * Int.negSucc k) : n + 1 = 2 * (k + 1) := by
  have e : Int.ofNat (n + 1) = Int.ofNat (2 * (k + 1)) := by
    have e1 : Int.ofNat (n + 1) = -(Int.negSucc n) := rfl
    have e2 : Int.ofNat (2 * (k + 1)) = -(2 * Int.negSucc k) := rfl
    rw [e1, e2, h]
  exact Int.ofNat.inj e

/-- **d4B x = true exactly when 4 divides x.** -/
theorem d4_iff (x : Int) : d4B x = true ↔ ∃ w : Int, x = 4 * w := by
  refine ⟨fun h => ?_, fun ⟨w, e⟩ => ?_⟩
  · cases x with
    | ofNat n =>
      have z := beq_zero _ h
      obtain ⟨q, e⟩ := r4_spec n
      rw [z] at e
      exact ⟨Int.ofNat q, by rw [e]; rfl⟩
    | negSucc n =>
      have z := beq_zero _ h
      obtain ⟨q, e⟩ := r4_spec (n + 1)
      rw [z] at e
      refine ⟨-(Int.ofNat q), ?_⟩
      have e1 : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
      rw [e1, e]
      show -(Int.ofNat (4 * q)) = 4 * -(Int.ofNat q)
      have e2 : Int.ofNat (4 * q) = 4 * Int.ofNat q := rfl
      rw [e2]
      generalize Int.ofNat q = y
      lib_int
  · cases x with
    | ofNat n =>
      cases w with
      | ofNat k =>
        have e' : n = 4 * k := Int.ofNat.inj e
        show Nat.beq (r4 n) 0 = true
        rw [e', r4_mul]
        rfl
      | negSucc k => exact Int.noConfusion e
    | negSucc n =>
      cases w with
      | ofNat k => exact Int.noConfusion e
      | negSucc k =>
        show Nat.beq (r4 (n + 1)) 0 = true
        rw [neg_of n k e, r4_mul]
        rfl

/-- **d2B x = true exactly when 2 divides x.** -/
theorem d2_iff (x : Int) : d2B x = true ↔ ∃ c : Int, x = 2 * c := by
  refine ⟨fun h => ?_, fun ⟨w, e⟩ => ?_⟩
  · cases x with
    | ofNat n =>
      have z := beq_zero _ h
      obtain ⟨q, e⟩ := r2_spec n
      rw [z] at e
      exact ⟨Int.ofNat q, by rw [e]; rfl⟩
    | negSucc n =>
      have z := beq_zero _ h
      obtain ⟨q, e⟩ := r2_spec (n + 1)
      rw [z] at e
      refine ⟨-(Int.ofNat q), ?_⟩
      have e1 : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
      rw [e1, e]
      show -(Int.ofNat (2 * q)) = 2 * -(Int.ofNat q)
      have e2 : Int.ofNat (2 * q) = 2 * Int.ofNat q := rfl
      rw [e2]
      generalize Int.ofNat q = y
      lib_int
  · cases x with
    | ofNat n =>
      cases w with
      | ofNat k =>
        have e' : n = 2 * k := Int.ofNat.inj e
        show Nat.beq (r2 n) 0 = true
        rw [e', r2_mul]
        rfl
      | negSucc k => exact Int.noConfusion e
    | negSucc n =>
      cases w with
      | ofNat k => exact Int.noConfusion e
      | negSucc k =>
        show Nat.beq (r2 (n + 1)) 0 = true
        rw [neg_of2 n k e, r2_mul]
        rfl

/-- The primary test: the imaginary part is even and real + imaginary - 1 is divisible by 4. -/
def primB (u : Int × Int) : Bool := d2B u.2 && d4B (u.1 + u.2 - 1)

theorem and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

/-- **primB u = true exactly when u is primary.** -/
theorem prim_iff (u : Int × Int) : primB u = true ↔ GaussPrimFac.Primary u := by
  refine ⟨fun h => ?_, fun ⟨c, w, e1, e2⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := and_true h
    obtain ⟨c, ec⟩ := (d2_iff _).1 h1
    obtain ⟨w, ew⟩ := (d4_iff _).1 h2
    refine ⟨c, w, ec, ?_⟩
    have k : u.1 + u.2 = (u.1 + u.2 - 1) + 1 := by
      generalize u.1 = a
      generalize u.2 = b
      lib_int
    rw [k, ew]
    generalize w = y
    lib_int
  · have h1 : d2B u.2 = true := (d2_iff _).2 ⟨c, e1⟩
    have h2 : d4B (u.1 + u.2 - 1) = true := (d4_iff _).2 ⟨w, by
      rw [e2]
      generalize w = y
      lib_int⟩
    show (d2B u.2 && d4B (u.1 + u.2 - 1)) = true
    rw [h1, h2]
    rfl

end PrimDec

#print axioms PrimDec.r4
#print axioms PrimDec.r2
#print axioms PrimDec.r4_spec
#print axioms PrimDec.r2_spec
#print axioms PrimDec.r4_mul
#print axioms PrimDec.r2_mul
#print axioms PrimDec.d4B
#print axioms PrimDec.d2B
#print axioms PrimDec.beq_zero
#print axioms PrimDec.beq_self
#print axioms PrimDec.neg_of
#print axioms PrimDec.neg_of2
#print axioms PrimDec.d4_iff
#print axioms PrimDec.d2_iff
#print axioms PrimDec.primB
#print axioms PrimDec.and_true
#print axioms PrimDec.prim_iff
