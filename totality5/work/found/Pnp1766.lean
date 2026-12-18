/-
  T330 piece 1766. found/Pnp1766 -- the skeleton of y is true below the induction point (route (a)-2,
  PNP_MAP note 91 progress 415, completeness step H6z-15a): in the strong induction over j (bnd_ind,
  Pnp1765) the goal cells Qc j' of the blocks j' < j give H (j' + 1) = v.2 for the value v of block j'
  (Qc, Pnp1285). When those values are the true values v2 j' (Pnp1261), whose skeleton part is
  skT (j' + 1), and H 0 is the true first skeleton (the first part of ppst_acc, Pnp1553), the skeleton H
  of y is the true skeleton on every block up to j (sk_below), which is the skeleton hypothesis of the
  honest checks at j (sk_hon of Pnp1759 speaks about the table; here the claimed skeleton itself).

  sk_below.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1261

namespace Found.Pnp1766

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp1254 (skT)

theorem sk_below (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (j : Nat) (h0 : H 0 = skT mw xw p b sz c k 0)
    (hs : forall j', j' < j -> H (j' + 1) = (Found.Pnp1261.v2 mw xw p b sz c k j').2) :
    forall u, u <= j -> H u = skT mw xw p b sz c k u
  | 0, _ => h0
  | u + 1, hu => hs u hu

end Found.Pnp1766

#print axioms Found.Pnp1766.sk_below
