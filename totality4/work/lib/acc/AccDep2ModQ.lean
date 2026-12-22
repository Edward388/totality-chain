import lib.acc.AccDep2Gen2
import lib.acc.AccSignQ
/-
  lib/acc/AccDep2ModQ.lean — T46 shared library, P vs NP cell 5' (round 379, wall W60: all MOD_q with 6 ≢ 0 mod q).
  MOD_q (q = Q + 1, 6 ≢ 0 mod q) is restriction-hard with C = 12 + Q (rhard_modq, from AccSignQ.lin_genQ), so a
  depth-2 circuit of MOD_6 gates (layer + top MOD_6 gate, any output map) computing MOD_q on n = m + 1 bits has
  2 n J ≤ 8 (12 + Q) W + n wires whenever 8 (12 + Q) 2^J ≤ n (dep2_modq): W = Omega(n log n) for every such q.
    hard_modq, rhard_modq, dep2_modq
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep2ModQ
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS gval)
open LibAccDep2Sub (sw_emb)
open LibAccDep2Hard (Hard6)
open LibAccDep2Gen2 (RHard hard_congr dep2_nlogn_gen)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccSignLinN (key12)

theorem hard_modq (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (k s L : Nat) (hL : 6 ^ L * 6 ^ s < 7 ^ L) (hn : L + Q ≤ k) :
    Hard6 (fun y => Nat.beq (md (Q + 1) (sw (fun _ => 1) y k)) 0) k s :=
  fun A Out hinv hc => LibAccSignQ.lin_genQ Q h6 s A L k hL hn Out hc hinv

/-- **MOD_q is restriction-hard with C = 12 + Q.** -/
theorem rhard_modq (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n : Nat) :
    RHard (fun x => Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) n (12 + Q) := by
  intro P s hs
  apply hard_congr _ (fun y => Nat.beq (md (Q + 1) (sw (fun _ => 1) y (cntS P n))) 0) _ _
    (fun y => by show Nat.beq (md (Q + 1) (sw (fun _ => 1) (LibAccDep2Sub.emb P y) n)) 0 = _; rw [sw_emb])
  apply hard_modq Q h6 (cntS P n) (s + 1) (12 * (s + 1 + 1)) (key12 (s + 1))
  refine Nat.le_trans ?_ hs
  rw [show (12 + Q) * (s + 2) = 12 * (s + 1 + 1) + Q + Q * (s + 1) by lib_nat]
  exact Nat.le_add_right _ _

/-- **n log n wires for MOD_q.** -/
theorem dep2_modq (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (m : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool)
    (J : Nat) (hJ : 8 * (12 + Q) * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (gval (m + 1) a h x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x (m + 1))) 0) :
    2 * (m + 1) * J ≤ 8 * (12 + Q) * gsum (fun i => cX (Ns a i) (m + 1)) r + (m + 1) :=
  dep2_nlogn_gen m a h r T _ (12 + Q) J (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 12 Q))
    (rhard_modq Q h6 (m + 1)) hJ hc

end LibAccDep2ModQ

#print axioms LibAccDep2ModQ.hard_modq
#print axioms LibAccDep2ModQ.rhard_modq
#print axioms LibAccDep2ModQ.dep2_modq
