/-
  T330 piece 579. found/Pnp579 -- few rounds on a short path (route W, algorithmic side: q4 of the
  IMP-style tree, the count of rounds behind the factor m^(s/(k+1))).

  In a sequence of rounds every round answers the variables of its block chain (ChainQ), so its
  answers are as many as the chain's (beta_len); if every round has more than k variables (LongL),
  a path of length s carries at most s/(k+1) rounds:
      (k + 1) * (number of rounds) <= length of the path                    (rounds_le).
    * beta_len, rounds_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp578
import lib.Semi

namespace Found.Pnp579

open Found.Pnp362 (pis)
open Found.Pnp364 (fsts fsts_len)
open Found.Pnp368 (len_app)
open Found.Pnp577 (Round ChainQ betas)
open Found.Pnp578 (LongL)

theorem beta_len (beta pi : List (Nat × Bool)) (h : fsts beta = fsts pi) : beta.length = pi.length := by
  rw [<- fsts_len beta, <- fsts_len pi, h]

theorem e1 (k n : Nat) : (k + 1) * (n + 1) = (k + 1) * n + (k + 1) := by lib_nat

theorem rounds_le (L : List Found.Pnp337.DNF) (k : Nat) :
    forall (rs : List Round) (a : Nat -> Option Bool), ChainQ L a rs -> LongL k rs ->
      (k + 1) * rs.length <= (betas rs).length
  | [], _, _, _ => Nat.zero_le _
  | (_, bs, beta) :: rs, _, hc, hl => by
    obtain ⟨_, _, hfs, hq⟩ := hc
    obtain ⟨hk, hl'⟩ := hl
    have ih := rounds_le L k rs _ hq hl'
    have hb : k + 1 <= beta.length := by
      rw [beta_len beta (pis bs) hfs]
      exact hk
    show (k + 1) * (rs.length + 1) <= (beta ++ betas rs).length
    rw [e1 k rs.length, len_app, Nat.add_comm beta.length]
    exact Nat.add_le_add ih hb

end Found.Pnp579

#print axioms Found.Pnp579.beta_len
#print axioms Found.Pnp579.e1
#print axioms Found.Pnp579.rounds_le
