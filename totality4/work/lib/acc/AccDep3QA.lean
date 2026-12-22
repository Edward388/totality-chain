/-
  lib/acc/AccDep3QA.lean — T46 shared library, P vs NP cell 5' (round 465, wall W60: the explicit depth-3 trade-off with
  polynomial loss). AccDepIndQA.dep_indQA unfolded for one middle layer (R, w, h): a depth-3 MOD_6 circuit computing
  MOD_q (q = p + 1 prime, 6 nonzero mod q) with bottom wires W_b and middle wires W_m satisfies, for all θ, D with
  2 θ W_b <= (D+1) n: the s <= W_b/(θ+1) big bottom gates, if (2s+1)(s+1) <= p, leave K0 blocks with
  n <= 2 (D+1)(K0+1) p (2s+1)(s+1) and 4 K0 J <= 192 W_m + K0 whenever 8 (24 + 2p) 2^J <= K0 (dep3_QA).
    dep3_QA
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepIndQA
namespace LibAccDep3QA
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (bv)
open LibAccDep3Wire (Nm)
open LibAccDepGen (outT)
open LibAccBlkZsQPart (Mz)

/-- **Depth 3, MOD_q, polynomial loss: the explicit trade-off.** -/
theorem dep3_QA (p : Nat) (hp : LibZp.Prime1 p) (h6 : md (p + 1) 6 ≠ 0) (r R n : Nat) (ab hb w h : Nat → Nat → Nat)
    (T : Nat → Bool)
    (hc : ∀ x, outT T r [(R, w, h)] (fun t => bv n ab hb t x) = Nat.beq (md (p + 1) (sw (fun _ => 1) x n)) 0)
    (θ D : Nat) (hW : 2 * (θ * gsum (fun t => cX (Ns ab t) n) R) ≤ (D + 1) * n) :
    ∃ s, (θ + 1) * s ≤ gsum (fun t => cX (Ns ab t) n) R ∧
      ((2 * s + 1) * (s + 1) ≤ p → ∃ K0, n ≤ 2 * ((D + 1) * ((K0 + 1) * Mz p s)) ∧
        (0 < K0 → ∀ J, 8 * (2 * 12 + 2 * p) * 2 ^ J ≤ K0 →
          4 * K0 * J ≤ 16 * 12 * gsum (fun i => cX (Nm (w i)) R) r + K0)) :=
  LibAccDepIndQA.dep_indQA p hp h6 r T [(R, w, h)] n ab hb hc θ D hW

end LibAccDep3QA

#print axioms LibAccDep3QA.dep3_QA
