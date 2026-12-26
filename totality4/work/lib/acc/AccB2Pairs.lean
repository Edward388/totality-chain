/-
  lib/acc/AccB2Pairs.lean — T46 shared library, P vs NP cell 5' (round 728). **Bit 1 of a count is the xor of all
  pairwise ands.** For a bit list L: bit1 (count L) = xor over i < j of (L_i and L_j) (bit1_pairs), written with the
  inner xor over j > i folded to L_i and par (count of the tail). So a MOD_2 top over gates that compute bit 1 of
  their own count (exact on sets of at most 5 inputs) computes bit 1 of the total count exactly when every pair of
  inputs lies in an odd number of gate sets (odd clique cover; 5' round 727).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Split
namespace LibAccB2Pairs
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccB2Cnf (par par_succ bit1_succ)
open LibAccB2Split (cntL)

/-- xor over j of (b and r_j). -/
def andX (b : Bool) : List Bool → Bool
  | [] => false
  | r :: R => xor (b && r) (andX b R)

/-- xor over all pairs i < j of (L_i and L_j). -/
def pairsX : List Bool → Bool
  | [] => false
  | b :: R => xor (andX b R) (pairsX R)

theorem andX_par (b : Bool) : ∀ R : List Bool, andX b R = (b && par (cntL R))
  | [] => by cases b <;> rfl
  | r :: R => by
    show xor (b && r) (andX b R) = (b && par (cond r 1 0 + cntL R))
    rw [andX_par b R]
    cases r with
    | false =>
      show xor (b && false) (b && par (cntL R)) = (b && par (0 + cntL R))
      rw [Nat.zero_add]; cases b <;> cases par (cntL R) <;> rfl
    | true =>
      show xor (b && true) (b && par (cntL R)) = (b && par (1 + cntL R))
      rw [Nat.add_comm 1, par_succ]; cases b <;> cases par (cntL R) <;> rfl

/-- **Bit 1 of a count is the xor of all pairwise ands.** -/
theorem bit1_pairs : ∀ L : List Bool, bit1 (cntL L) = pairsX L
  | [] => rfl
  | b :: R => by
    show bit1 (cond b 1 0 + cntL R) = xor (andX b R) (pairsX R)
    rw [andX_par, ← bit1_pairs R]
    cases b with
    | false => show bit1 (0 + cntL R) = xor false (bit1 (cntL R)); rw [Nat.zero_add]; cases bit1 (cntL R) <;> rfl
    | true =>
      show bit1 (1 + cntL R) = xor (true && par (cntL R)) (bit1 (cntL R))
      rw [Nat.add_comm 1, bit1_succ]; cases bit1 (cntL R) <;> cases par (cntL R) <;> rfl

end LibAccB2Pairs

#print axioms LibAccB2Pairs.andX
#print axioms LibAccB2Pairs.pairsX
#print axioms LibAccB2Pairs.andX_par
#print axioms LibAccB2Pairs.bit1_pairs
