/-
  T330 piece 577. found/Pnp577 -- rounds as block chains (route W, algorithmic side: the
  encoding of a path of the IMP-style tree, Pnp572.seqQ).

  A round on D at rho queries the variables of the longest canonical branch pi = lpath (ct D rho);
  since pi is a root-to-leaf path of the canonical tree, it is the answer list of a block chain over
  D from rho (round_chain, through Pnp429.ct_blocksC and Pnp430.chain_of_blkC), with every block
  variable a variable of D. A path of seqQ answers the same variables with its own values beta, and
  the next round starts from rho updated by beta. ChainQ records a sequence of rounds: each is a
  DNF of the list, a chain over it from the current state, and answers beta to the same variables.
    * Round, ChainQ, allQ, betas; round_chain.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp576

namespace Found.Pnp577

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT ct vs)
open Found.Pnp343 (ct_good)
open Found.Pnp344 (updL)
open Found.Pnp350 (Cst)
open Found.Pnp362 (Blocks Chain pis allB)
open Found.Pnp364 (fsts Sz)
open Found.Pnp370 (PB)
open Found.Pnp429 (ct_blocksC)
open Found.Pnp430 (chain_of_blkC)
open Found.Pnp571 (lpath lpath_follows)

/-- One round: a DNF, its block chain, and the answers given on the path. -/
abbrev Round := DNF × Blocks × List (Nat × Bool)

/-- A sequence of rounds over the DNFs of Ds from the state a. -/
def ChainQ (Ds : List DNF) : (Nat -> Option Bool) -> List Round -> Prop
  | _, [] => True
  | a, (D, bs, beta) :: rs => D ∈ Ds /\ Chain D a bs /\ fsts beta = fsts (pis bs) /\
      ChainQ Ds (updL a beta) rs

/-- All block variables of the rounds. -/
def allQ : List Round -> List Nat
  | [] => []
  | (_, bs, _) :: rs => allB bs ++ allQ rs

/-- All answers given on the path. -/
def betas : List Round -> List (Nat × Bool)
  | [] => []
  | (_, _, beta) :: rs => beta ++ betas rs

/-- The longest canonical branch is the answer list of a block chain. -/
theorem round_chain (D : DNF) (hcs : forall t, t ∈ D -> Cst t) (rho : Nat -> Option Bool) :
    Exists fun bs : Blocks => Chain D rho bs /\ pis bs = lpath (ct D rho) /\ Sz D bs /\
      allB bs = fsts (lpath (ct D rho)) /\ (forall u, u ∈ allB bs -> Exists fun t : Term => t ∈ D /\ u ∈ vs t) /\
      PB bs := by
  obtain ⟨c, hc⟩ := lpath_follows (ct D rho)
  exact chain_of_blkC D rho _ hcs (ct_blocksC c D rho _ hc) (ct_good D rho _ (.leaf c) hc)

end Found.Pnp577

#print axioms Found.Pnp577.round_chain
