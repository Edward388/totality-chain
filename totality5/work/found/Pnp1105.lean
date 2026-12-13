/-
  T330 piece 1105. found/Pnp1105 -- every level SigK k is closed under polynomial-time many-one
  reductions and under union and intersection with P_RM languages (route (a)-3, the closure facts
  used to move between the levels: special cases of the selection closure Pnp1086.sigK_sel, with
  constant tests for the reduction and the identity map for the Boolean operations).

  sig_red: L in SigK k and g computable with polynomial output length give L o g in SigK k.
  sig_orP, sig_andP: union and intersection with a P_RM test.
    * sig_red, sig_orP, sig_andP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1102

namespace Found.Pnp1105

open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF)
open Found.Pnp914 (SigK)
open Found.Pnp1086 (sigK_congr sigK_sel)

theorem sig_red (k : Nat) (L : List Bool -> Bool) (h : SigK k L) (g : List Bool -> List Bool) (cg : PE)
    (cfg : CompF Found.Pnp267.T g) (lg : forall u, (g u).length <= pe cg u.length) : SigK k (fun u => L (g u)) :=
  sigK_congr k _ _ (sigK_sel k L h g cg (fun _ => false) (fun _ => true) cfg lg
    (Found.Pnp271.cf_const _ [false]) (Found.Pnp271.cf_const _ [true]))
    (fun u => by show ((false || L (g u)) && true) = L (g u); cases L (g u) <;> rfl)

theorem sig_orP (k : Nat) (L : List Bool -> Bool) (h : SigK k L) (a : List Bool -> Bool)
    (ha : Found.Pnp1010.BF Found.Pnp267.T a) : SigK k (fun u => a u || L u) :=
  sigK_congr k _ _ (sigK_sel k L h (fun z => z) .x a (fun _ => true) (Found.Owf219.cf_id _) (fun _ => Nat.le_refl _)
    ha (Found.Pnp271.cf_const _ [true]))
    (fun u => by show ((a u || L u) && true) = (a u || L u); cases (a u || L u) <;> rfl)

theorem sig_andP (k : Nat) (L : List Bool -> Bool) (h : SigK k L) (b : List Bool -> Bool)
    (hb : Found.Pnp1010.BF Found.Pnp267.T b) : SigK k (fun u => L u && b u) :=
  sigK_congr k _ _ (sigK_sel k L h (fun z => z) .x (fun _ => false) b (Found.Owf219.cf_id _) (fun _ => Nat.le_refl _)
    (Found.Pnp271.cf_const _ [false]) hb)
    (fun _ => rfl)

end Found.Pnp1105

#print axioms Found.Pnp1105.sig_red
#print axioms Found.Pnp1105.sig_orP
#print axioms Found.Pnp1105.sig_andP
