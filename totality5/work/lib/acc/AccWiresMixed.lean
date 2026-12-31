/-
  lib/acc/AccWiresMixed.lean — T46 shared library, P vs NP cell 5' (round 835). **K5: wire lower bound for mixed-weight
  depth-2 MOD_6 circuits computing the second count bit.** With weights in {0, 1, 2, 4, 5} (zero on gates g >= r), the
  wire count W = sum over inputs x < n of |{g < r : a g x != 0}| satisfies n * (M + 1) <= W whenever
  (4 + 2 * 6^M) * 2^M + 1 < n (wires_mixed); so W >= n * log_12((n - 1) / 6). Monotone signature bound (fM_mono, pow_mono)
  and a lower sum bound (sumC_ge). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSigCount
namespace LibAccWiresMixed
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccZsList (len)
open LibAccB2PairCapM (sumC)
open LibAccSigFiber (sig)
open LibAccSigCount (sig_count)

theorem pow_mono (b : Nat) (hb : 1 ≤ b) (m : Nat) : ∀ k, b ^ m ≤ b ^ (m + k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    show b ^ m ≤ b ^ (m + k) * b
    have := Nat.mul_le_mul (pow_mono b hb m k) hb
    rw [Nat.mul_one] at this; exact this

def fM (m : Nat) : Nat := (4 + 2 * 6 ^ m) * 2 ^ m

theorem fM_mono (m M : Nat) (h : m ≤ M) : fM m ≤ fM M := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk]
  exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (pow_mono 6 (Nat.le_of_ble_eq_true rfl) m k)) 4)
    (pow_mono 2 (Nat.le_of_ble_eq_true rfl) m k)

theorem sumC_ge (f : Nat → Nat) (b : Nat) : ∀ C, (∀ c, c < C → b ≤ f c) → b * C ≤ sumC C f
  | 0, _ => Nat.zero_le _
  | C + 1, h => by
    show b * (C + 1) ≤ sumC C f + f C
    rw [Nat.mul_succ]
    exact Nat.add_le_add (sumC_ge f b C (fun c hc => h c (Nat.lt_succ_of_lt hc))) (h C (Nat.lt_succ_self C))

/-- Every input has a signature of size above M. -/
theorem sig_large (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (ha0 : ∀ g e, r ≤ g → a g e = 0)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n))
    (M : Nat) (hM : fM M + 1 < n) (x : Nat) (hx : x < n) : M + 1 ≤ len (sig a r x) :=
  match Nat.lt_or_ge M (len (sig a r x)) with
  | Or.inl l => l
  | Or.inr g => by
    have h1 := sig_count n r h a hw ha0 hC x hx
    have h2 : fM (len (sig a r x)) + 1 ≤ fM M + 1 := Nat.add_le_add_right (fM_mono _ _ g) 1
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hM) (Nat.lt_irrefl n)

/-- **K5 (mixed weights):** n * (M + 1) <= W whenever (4 + 2 * 6^M) * 2^M + 1 < n. -/
theorem wires_mixed (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (ha0 : ∀ g e, r ≤ g → a g e = 0)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n))
    (M : Nat) (hM : (4 + 2 * 6 ^ M) * 2 ^ M + 1 < n) :
    (M + 1) * n ≤ sumC n (fun x => len (sig a r x)) :=
  sumC_ge _ (M + 1) n (fun x hx => sig_large n r h a hw ha0 hC M hM x hx)

end LibAccWiresMixed

#print axioms LibAccWiresMixed.pow_mono
#print axioms LibAccWiresMixed.fM
#print axioms LibAccWiresMixed.fM_mono
#print axioms LibAccWiresMixed.sumC_ge
#print axioms LibAccWiresMixed.sig_large
#print axioms LibAccWiresMixed.wires_mixed
