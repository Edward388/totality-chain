/-
  T330 piece 1497. found/Pnp1497 -- the goal block cell from the value of the block (route (a)-2,
  PNP_MAP note 91 progress 125): once the given value t u of node u is the value F u ps computed
  from its predecessor values (as tv_F2 of Pnp1496 gives for a checked block), the value valW
  (Pnp1283) of u is t u whether or not u is on the J list (valW_of_eq). The cell Qc (Pnp1285) of u
  then asks only about t u: the next skeleton entry is its second component and, on the last
  block, Acc accepts it (qc_tv). So the goal block check has to compare the next skeleton entry
  and run Acc on the value read off the table, nothing more.

  valW_of_eq, qc_tv.
    * valW_of_eq, qc_tv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1496

namespace Found.Pnp1497

open Found.Pnp690 (look)
open Found.Pnp752 (V2)
open Found.Pnp1279 (vw)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)

/-- The value of a node whose given value is its computed value. -/
theorem valW_of_eq (d : V2) (pr : Nat -> List Nat) (F : Nat -> List V2 -> V2) (J : Nat -> Bool)
    (t : Nat -> V2) (w : List (Prod Nat V2)) (u : Nat)
    (h : t u = F u (look (vw d J t w) (pr u))) :
    valW d pr F J t w u = t u := by
  show (match J u with
      | true => t u
      | false => F u (look (vw d J t w) (pr u))) = t u
  cases J u with
  | true => rfl
  | false => exact h.symm

/-- The cell of a node from its given value. -/
theorem qc_tv (d : V2) (pr : Nat -> List Nat) (F : Nat -> List V2 -> V2) (J : Nat -> Bool)
    (t : Nat -> V2) (w : List (Prod Nat V2)) (H : Nat -> List (Prod Nat Nat)) (Acc : V2 -> Bool)
    (N u : Nat)
    (h : t u = F u (look (vw d J t w) (pr u)))
    (hs : u < N -> H (u + 1) = (t u).2)
    (ha : u = N -> Acc (t u) = true) :
    Qc F J t H Acc N u (valW d pr F J t w u) (look (vw d J t w) (pr u)) := by
  rw [valW_of_eq d pr F J t w u h]
  exact ⟨fun _ => h, hs, ha⟩

end Found.Pnp1497

#print axioms Found.Pnp1497.valW_of_eq
#print axioms Found.Pnp1497.qc_tv
