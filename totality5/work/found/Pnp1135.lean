/-
  T330 piece 1135. found/Pnp1135 -- if NP_RM is inside P_RM then every level and every co-level is
  the bottom middle class (route (a)-3: Pnp914 sigK_collapse puts every level inside P_RM; a
  co-level language has its complement at that level, so the complement is in P_RM, and P_RM is
  closed under complement, Pnp761; with Pnp1128 both give DeltaK 0).

  sig_delta0, pi_delta0.
    * sig_delta0, pi_delta0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1131

namespace Found.Pnp1135

open Found.Owf4 (InPrm InNPrm)
open Found.Pnp914 (SigK sigK_collapse)
open Found.Pnp1117 (PiK DeltaK)

theorem sig_delta0 (h : forall L, InNPrm L -> InPrm L) (k : Nat) (L : List Bool -> Bool) (hL : SigK k L) :
    DeltaK 0 L :=
  Found.Pnp1128.delta0_of L (sigK_collapse h k L hL)

theorem pi_delta0 (h : forall L, InNPrm L -> InPrm L) (k : Nat) (L : List Bool -> Bool) (hL : PiK k L) :
    DeltaK 0 L := by
  have hc : InPrm (fun x => !(L x)) := sigK_collapse h k _ hL
  have hp : InPrm L := Found.Pnp1086.sigK_congr 0 _ _ (Found.Pnp761.p_compl _ hc) (fun x => Found.Pnp1120.nn (L x))
  exact Found.Pnp1128.delta0_of L hp

end Found.Pnp1135

#print axioms Found.Pnp1135.sig_delta0
#print axioms Found.Pnp1135.pi_delta0
