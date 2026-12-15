/-
  T330 piece 1549. found/Pnp1549 -- the acceptance test on the last node (route (a)-2, PNP_MAP note 91
  progress 182, step (c2-d)): the acceptance test Acc of Qc (Pnp1285) is made concrete as a compare
  of the pc component of a value with the accepting pc a (accPc). On the table value tv (Pnp1479) it
  reads the pc cell of the node (acc_tv). qc_goal: with the table skeleton taken one node on from the
  skeleton H (skT u = H (u + 1)), the skeleton condition of Qc holds by definition, so a node whose
  table value is its F value and whose pc cell is a at the last node N satisfies Qc (qc_tv, Pnp1497).

  accPc, acc_tv, qc_goal.
    * acc_tv, qc_goal.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1497
import found.Pnp1479

namespace Found.Pnp1549

open Found.Pnp690 (look)
open Found.Pnp752 (V2)
open Found.Pnp1279 (vw)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1479 (tv)

/-- The acceptance test: the pc component is the accepting pc. -/
def accPc (a : Nat) (v : V2) : Bool := Nat.beq v.1.1 a

/-- On a table value the test reads the pc cell. -/
theorem acc_tv (xs : List (List Bool)) (k W nk : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (skT : Nat -> List (Prod Nat Nat)) (a u : Nat) (h : pcT u = a) :
    accPc a (tv xs k W nk Ps pcT skT u) = true := by
  show Nat.beq (pcT u) a = true
  rw [h]; exact Found.Pnp20.beq_refl' a

/-- A node whose table value is its F value, with the skeleton one node on, satisfies Qc. -/
theorem qc_goal (d : V2) (pr : Nat -> List Nat) (F : Nat -> List V2 -> V2) (J : Nat -> Bool)
    (xs : List (List Bool)) (k W nk : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (H : Nat -> List (Prod Nat Nat)) (w : List (Prod Nat V2)) (a N u : Nat)
    (h : tv xs k W nk Ps pcT (fun u => H (u + 1)) u =
      F u (look (vw d J (tv xs k W nk Ps pcT (fun u => H (u + 1))) w) (pr u)))
    (ha : u = N -> pcT u = a) :
    Qc F J (tv xs k W nk Ps pcT (fun u => H (u + 1))) H (accPc a) N u
      (valW d pr F J (tv xs k W nk Ps pcT (fun u => H (u + 1))) w u)
      (look (vw d J (tv xs k W nk Ps pcT (fun u => H (u + 1))) w) (pr u)) :=
  Found.Pnp1497.qc_tv d pr F J _ w H (accPc a) N u h (fun _ => rfl)
    (fun e => acc_tv xs k W nk Ps pcT _ a u (ha e))

end Found.Pnp1549

#print axioms Found.Pnp1549.acc_tv
#print axioms Found.Pnp1549.qc_goal
