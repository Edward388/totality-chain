/-
  T330 piece 3089. found/Pnp3089 -- H67 route (i), MagU piece MU3c-20b: the current point on an invariant state.
  On a state with the invariant InvL Bd xs ys cR the decoded current point yaS s is the invariant's value y, so it
  satisfies Bd (yaS_inv, by yaS_at of Pnp3081). Under the loop bound BdS m PB with point codes of length at most P,
  the hypothesis hy of the round loop follows: the point code has length at most 12m+6+P and its count at most m
  (hy_inv, by ct_le of Pnp3085).
    * yaS_inv, hy_inv.
  CIC dependence: none.
-/
import found.Pnp3088
namespace Found.Pnp3089
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3028 (CT)
open Found.Pnp3077 (yaS)
open Found.Pnp3080 (InvL)
open Found.Pnp3081 (yaS_at)
open Found.Pnp3082 (BdS)
open Found.Pnp3085 (ct_le)

variable {T : Ty}

/-- **the decoded current point satisfies the bound.** -/
theorem yaS_inv (Bd : Ty.D (CT T) -> Prop) (xs ys : List (List Bool)) (cR s : List Bool) (h : InvL Bd xs ys cR s) :
    Bd (yaS T s) :=
  match h with
  | Exists.intro y hy => by
    rw [hy.1]
    show Bd (yaS T (Found.Pnp3069.st (Found.Pnp614.cList (fun x => x) xs) cR
      (Found.Pnp4.enc (Found.Pnp614.cList (fun x => x) ys) []) (cV (vc (CT T) y))))
    rw [yaS_at]
    exact hy.2

theorem ct_leY (m P : Nat) (PB : Ty.D T -> Prop) (hP : forall q, PB q -> (cV (vc T q)).length <= P) :
    forall y : Nat × Ty.D T, BdS m PB (y : Ty.D (CT T)) -> (cV (vc (CT T) (y : Ty.D (CT T)))).length <= 12 * m + 6 + P
  | (n, q), hb => ct_le m P PB hP n q hb

/-- **the hypothesis hy on an invariant state.** -/
theorem hy_inv (m P : Nat) (PB : Ty.D T -> Prop) (hP : forall q, PB q -> (cV (vc T q)).length <= P)
    (xs ys : List (List Bool)) (cR s : List Bool) (h : InvL (BdS m PB) xs ys cR s) :
    (cV (vc (CT T) (yaS T s))).length <= 12 * m + 6 + P /\ Nat.le (yaS T s).1 m :=
  have hb := yaS_inv (BdS m PB) xs ys cR s h
  And.intro (ct_leY m P PB hP (yaS T s) hb) hb.1

end Found.Pnp3089

#print axioms Found.Pnp3089.yaS_inv
#print axioms Found.Pnp3089.ct_leY
#print axioms Found.Pnp3089.hy_inv
