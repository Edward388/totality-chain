/-
  lib/BlockSum.lean — T46 shared library, cycle 188: sums nonzero only at multiples — Σ_{k=1}^{dm} g k = Σ_{j=1}^{m} g (d j).

    S n g              Σ_{k=1}^{n} g k        (via LibTern2.sR)
    sR_add             Σ_{i<a+b} f i = Σ_{i<a} f i + Σ_{i<b} f (a + i)
    block_zero         if 0 < t < d then d ∤ d m + t
    block_sum          d > 0, (∀ k, ¬ d ∣ k → g k = 0) ⇒ S (d m) g = S m (fun j => g (d j))
  (First step of Gauss's identity Σ_{d∣n} φ(d) = n.)
  Lean 4 core only, no axioms.
-/
import lib.TernaryCount2
import lib.BoolNat

namespace LibBlock
open LibMod LibTern2

def S (n : Nat) (g : Nat → Nat) : Nat := sR n (fun i => g (i + 1))

theorem sR_add (f : Nat → Nat) (a : Nat) : ∀ b, sR (a + b) f = sR a f + sR b (fun i => f (a + i))
  | 0 => by show sR a f = sR a f + 0; rfl
  | b + 1 => by
    show sR (a + b) f + f (a + b) = sR a f + (sR b (fun i => f (a + i)) + f (a + b))
    rw [sR_add f a b, Nat.add_assoc]

theorem block_zero {d m t : Nat} (hd : 0 < d) (ht0 : 0 < t) (htd : t < d) : ¬ d ∣ d * m + t := by
  intro h
  have := md_zero_of_dvd hd h
  rw [show d * m + t = t + d * m by lib_nat, md_add_mul hd, md_of_lt hd htd] at this
  rw [this] at ht0; exact Nat.lt_irrefl 0 ht0

/-- On one block d(m) + 1 … d(m+1) only the last term survives. -/
theorem block_one {d : Nat} (hd : 0 < d) (g : Nat → Nat) (hg : ∀ k, ¬ d ∣ k → g k = 0) (m : Nat) :
    ∀ t, t ≤ d → sR t (fun i => g (d * m + i + 1)) = cond (Nat.beq t d) (g (d * m + d)) 0
  | 0, _ => by
    show 0 = cond (Nat.beq 0 d) _ 0
    cases d with
    | zero => exact absurd hd (Nat.lt_irrefl 0)
    | succ d => rfl
  | t + 1, ht => by
    show sR t (fun i => g (d * m + i + 1)) + g (d * m + t + 1) = cond (Nat.beq (t + 1) d) (g (d * m + d)) 0
    rw [block_one hd g hg m t (Nat.le_of_lt ht)]
    have htd : t < d := ht
    have h1 : Nat.beq t d = false := LibBoolNat.ne_beq (fun e => Nat.lt_irrefl _ (e ▸ htd))
    rw [h1]
    cases Nat.lt_or_eq_of_le ht with
    | inl hl =>
      have h2 : Nat.beq (t + 1) d = false := LibBoolNat.ne_beq (fun e => Nat.lt_irrefl _ (e ▸ hl))
      rw [h2, show d * m + t + 1 = d * m + (t + 1) by lib_nat, hg _ (block_zero hd (Nat.succ_le_succ (Nat.zero_le t)) hl)]
      rfl
    | inr he =>
      rw [show d * m + t + 1 = d * m + (t + 1) by lib_nat, he, LibMod.beq_self]
      show 0 + g (d * m + d) = g (d * m + d); rw [Nat.zero_add]

/-- **Block sum.** -/
theorem block_sum {d : Nat} (hd : 0 < d) (g : Nat → Nat) (hg : ∀ k, ¬ d ∣ k → g k = 0) :
    ∀ m, S (d * m) g = S m (fun j => g (d * j))
  | 0 => by show sR (d * 0) _ = 0; rw [show d * 0 = 0 by lib_nat]; rfl
  | m + 1 => by
    show sR (d * (m + 1)) (fun i => g (i + 1)) = sR m (fun i => g (d * (i + 1))) + g (d * (m + 1))
    rw [show d * (m + 1) = d * m + d by lib_nat, sR_add]
    have ih := block_sum hd g hg m
    unfold S at ih
    rw [ih]
    have hb := block_one hd g hg m d (Nat.le_refl d)
    rw [LibMod.beq_self] at hb
    rw [show sR d (fun i => g (d * m + i + 1)) = g (d * m + d) from hb]

end LibBlock

#print axioms LibBlock.sR_add
#print axioms LibBlock.block_sum

#print axioms LibBlock.block_zero
#print axioms LibBlock.block_one
