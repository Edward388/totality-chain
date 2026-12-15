/-
  T330 piece 1550. found/Pnp1550 -- the acceptance test from a passed pc compare (route (a)-2,
  PNP_MAP note 91 progress 183, step (c2-d)): the pc compare PcEqAt (Pnp1501) of the pc cell of the
  last node N = j + 1 (node bits jv of width W) against a register holding onesL a passes only when
  the pc cell of N holds a (hpc_tab, Pnp1502); then the acceptance test accPc a (Pnp1549) holds on
  the table value of N with the pc table pcTab (acc_sound), and Qc holds at N for a node whose table
  value is its F value (qc_last, with qc_goal).

  acc_sound, qc_last.
    * acc_sound, qc_last.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1549
import found.Pnp1502

namespace Found.Pnp1550

open Found.Pnp690 (look)
open Found.Pnp752 (V2)
open Found.Pnp774 (binV)
open Found.Pnp779 (onesL)
open Found.Pnp1279 (vw)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1353 (eqB)
open Found.Pnp1479 (tv)
open Found.Pnp1502 (pcTab)
open Found.Pnp1549 (accPc)

/-- A passed pc compare against onesL a at the last node gives the acceptance test. -/
theorem acc_sound (xs : List (List Bool)) (k W nk : Nat) (Ps : Nat -> List Bool) (psPc jv : List Bool)
    (skT : Nat -> List (Prod Nat Nat)) (a j : Nat) (hl : jv.length = W) (hj : binV jv = j + 1)
    (h : eqB (onesL (binV (rdL xs k (binV (rA psPc jv)) W []))) (onesL a) = true) :
    accPc a (tv xs k W nk Ps (pcTab xs k W psPc) skT (j + 1)) = true :=
  Found.Pnp1549.acc_tv xs k W nk Ps (pcTab xs k W psPc) skT a (j + 1)
    (Found.Pnp1502.hpc_tab xs k W psPc jv j a hl hj h).symm

/-- Qc at the last node from its F value and a passed acceptance compare. -/
theorem qc_last (d : V2) (pr : Nat -> List Nat) (F : Nat -> List V2 -> V2) (J : Nat -> Bool)
    (xs : List (List Bool)) (k W nk : Nat) (Ps : Nat -> List Bool) (psPc jv : List Bool)
    (H : Nat -> List (Prod Nat Nat)) (w : List (Prod Nat V2)) (a j : Nat)
    (hl : jv.length = W) (hj : binV jv = j + 1)
    (h : tv xs k W nk Ps (pcTab xs k W psPc) (fun u => H (u + 1)) (j + 1) =
      F (j + 1) (look (vw d J (tv xs k W nk Ps (pcTab xs k W psPc) (fun u => H (u + 1))) w) (pr (j + 1))))
    (hc : eqB (onesL (binV (rdL xs k (binV (rA psPc jv)) W []))) (onesL a) = true) :
    Qc F J (tv xs k W nk Ps (pcTab xs k W psPc) (fun u => H (u + 1))) H (accPc a) (j + 1) (j + 1)
      (valW d pr F J (tv xs k W nk Ps (pcTab xs k W psPc) (fun u => H (u + 1))) w (j + 1))
      (look (vw d J (tv xs k W nk Ps (pcTab xs k W psPc) (fun u => H (u + 1))) w) (pr (j + 1))) :=
  Found.Pnp1549.qc_goal d pr F J xs k W nk Ps (pcTab xs k W psPc) H w a (j + 1) (j + 1) h
    (fun _ => (Found.Pnp1502.hpc_tab xs k W psPc jv j a hl hj hc).symm)

end Found.Pnp1550

#print axioms Found.Pnp1550.acc_sound
#print axioms Found.Pnp1550.qc_last
