/-
  T330 piece 1916. found/Pnp1916 -- the bounded checks give the checks through every list (route
  (a)-2, PNP_MAP note 91 progress 586, completeness step H9d1e25-10l): when the checks of every node
  j <= N hold through every consistent covering list whose nodes are below j (the form frame_Y of
  Pnp1915 concludes), they hold at the true values (chk_iffB, Pnp1907), and so, by the other direction
  of chk_iff (Pnp1283), through every consistent covering list of bounded length, whatever its nodes
  (chk_all). This is the form the goal cells of the certificate (cells_all, Pnp1789; qc_all, Pnp1770)
  ask for.

  chk_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1907

namespace Found.Pnp1916

set_option autoImplicit false

open Found.Pnp690 (look)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1282 (Up Inc)
open Found.Pnp1283 (valW)

theorem chk_all {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) (N M B : Nat) (hB : forall j, (pr j).length * M <= B)
    (hM : forall j, j < N + 1 -> forall l, Up pr J j l -> Inc l -> l.length <= M)
    (Q : Nat -> α -> List α -> Prop)
    (h : forall j, j < N + 1 -> forall w, (forall e, e ∈ w -> e.1 < j) -> w.length <= B -> Cons d pr F J g w ->
      CovW pr J w j -> Q j (valW d pr F J g w j) (look (vw d J g w) (pr j))) :
    forall j, j < N + 1 -> forall w, w.length <= B -> Cons d pr F J g w -> CovW pr J w j ->
      Q j (valW d pr F J g w j) (look (vw d J g w) (pr j)) :=
  (Found.Pnp1283.chk_iff d pr F J g hpr N M B hB hM Q).mp
    (Found.Pnp1907.chk_iffB d pr F J g hpr N M B hB hM Q h)

end Found.Pnp1916

#print axioms Found.Pnp1916.chk_all
