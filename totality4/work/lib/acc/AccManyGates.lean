/-
  lib/acc/AccManyGates.lean — T46 shared library, P vs NP cell 5' (round 849). **Pairs with a long common support
  lie in many gates.** For a MOD_2-of-MOD_6 circuit with weights in {0, 1, 2, 4, 5} (zero on gates g >= r)
  computing the second count bit, and a pair i != j below n contained (with nonzero weights) in t gates: every
  repetition-free list of other positions that have nonzero weight in all t gates has length at most 3 + 2 * 6^t
  (AccPairTrace.pair_trace), so if more than 3 + 2 * 6^t such positions exist, more than t gates contain the pair
  (many_gates); with t = 2, a common support of more than 75 positions forces a third gate (third_gate).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairTrace
namespace LibAccManyGates
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccZsList (len app)
open LibAccNatListCnt (cnt allG)
open LibAccB2PairCap (cp inU allG_of)
open LibAccB2PairCapM (b2_pair_capM q_bound)
open LibAccGateList (upto upto_mem mem_upto codeL codeL_lt codeL_inj)
open LibAccSigFiber (w_lt6)
open LibAccWiresMixed (pow_mono)
open LibAccPairTrace (pair_trace)

/-- **A pair whose common nonzero support is long lies in many gates.** If more than 3 + 2 * 6^t positions (besides
    the pair) have nonzero weight in every gate containing the pair, then more than t gates contain the pair. -/
theorem many_gates (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (ha0 : ∀ g e, r ≤ g → a g e = 0)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n))
    (i j : Nat) (hij : i ≠ j) (hi : i < n) (hj : j < n)
    (l : List Nat) (hlU : ∀ e, e ∈ l → inU a i j n r e = true) (hpl : ∀ q, cnt q (app [i, j] l) ≤ 1)
    (t : Nat) (hlong : 3 + 2 * 6 ^ t < len l) : t < len (upto (cp a i j) r) := by
  have hb := pair_trace n r h a hw ha0 hC i j hij hi hj l hlU hpl
  match Nat.lt_or_ge t (len (upto (cp a i j) r)) with
  | Or.inl ht => exact ht
  | Or.inr ht =>
    obtain ⟨k, hk⟩ := Nat.le.dest ht
    have hp : 6 ^ len (upto (cp a i j) r) ≤ 6 ^ t := by
      rw [← hk]; exact pow_mono 6 (Nat.le.intro (k := 5) rfl) _ k
    have h2 : 3 + 2 * 6 ^ len (upto (cp a i j) r) ≤ 3 + 2 * 6 ^ t :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 hp) 3
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hb h2) hlong) (Nat.lt_irrefl _)

/-- **Two gates are not enough** (t = 2): a common nonzero support of more than 75 positions forces a third gate. -/
theorem third_gate (n r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hw : ∀ g e, a g e = 0 ∨ a g e = 1 ∨ a g e = 2 ∨ a g e = 4 ∨ a g e = 5) (ha0 : ∀ g e, r ≤ g → a g e = 0)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n))
    (i j : Nat) (hij : i ≠ j) (hi : i < n) (hj : j < n)
    (l : List Nat) (hlU : ∀ e, e ∈ l → inU a i j n r e = true) (hpl : ∀ q, cnt q (app [i, j] l) ≤ 1)
    (hlong : 75 < len l) : 3 ≤ len (upto (cp a i j) r) :=
  many_gates n r h a hw ha0 hC i j hij hi hj l hlU hpl 2 hlong

end LibAccManyGates

#print axioms LibAccManyGates.many_gates
#print axioms LibAccManyGates.third_gate
