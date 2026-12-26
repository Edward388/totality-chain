/-
  lib/acc/AccCircDiff.lean — T46 shared library, P vs NP cell 5' (round 1104, step (2) of the block_unique plan,
  PNP_MAG 1102). An XOR circuit xsN of MOD_3 gates on block unions (circ) has block-b difference equal to the XOR
  circuit circD of its gates' differences: gates not containing b drop out, the others become dl phi (circ_diff).
    xsN, circ, circD, xor4, circ_diff
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlockDiff
namespace LibAccCircDiff
set_option autoImplicit false
open LibAccDelta3 (T3 nc dl)
open LibAccSubXor (ev ev_dl)
open LibAccBlockDiff (sU bump gate_diff_out gate_diff_in)

/-- XOR of r gate values on block residues. -/
def xsN (F : Nat → (Nat → Nat) → Bool) : Nat → (Nat → Nat) → Bool
  | 0, _ => false
  | r + 1, a => xor (xsN F r a) (F r a)

/-- the circuit of gates ev (t g) (sU (U g) a K). -/
def circ (U : Nat → Nat → Bool) (t : Nat → T3) (K : Nat) : Nat → (Nat → Nat) → Bool :=
  fun g a => ev (t g) (sU (U g) a K)

/-- its block-b difference: the gates containing b, with dl. -/
def circD (U : Nat → Nat → Bool) (t : Nat → T3) (K b : Nat) : Nat → (Nat → Nat) → Bool :=
  fun g a => cond (U g b) (ev (dl (t g)) (sU (U g) a K)) false

theorem xor4 (p q u v : Bool) : xor (xor p q) (xor u v) = xor (xor p u) (xor q v) := by
  cases p <;> cases q <;> cases u <;> cases v <;> rfl

/-- **The block difference of an XOR circuit** is the XOR circuit of the differences of its gates. -/
theorem circ_diff (U : Nat → Nat → Bool) (t : Nat → T3) (K b : Nat) (hb : b < K) (a : Nat → Nat) :
    ∀ r, xor (xsN (circ U t K) r (bump a b)) (xsN (circ U t K) r a) = xsN (circD U t K b) r a
  | 0 => rfl
  | r + 1 => by
    show xor (xor (xsN (circ U t K) r (bump a b)) (circ U t K r (bump a b)))
        (xor (xsN (circ U t K) r a) (circ U t K r a)) = xor (xsN (circD U t K b) r a) (circD U t K b r a)
    rw [xor4, circ_diff U t K b hb a r]
    congr
    unfold circ circD
    cases e : U r b with
    | false => exact gate_diff_out (U r) (t r) a b K e
    | true => exact gate_diff_in (U r) (t r) a b K e hb

end LibAccCircDiff

#print axioms LibAccCircDiff.xor4
#print axioms LibAccCircDiff.circ_diff
