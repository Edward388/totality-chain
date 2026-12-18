/-
  T330 piece 1750. found/Pnp1750 -- the item hypothesis of the accepted check from the honest layout
  (route (a)-2, PNP_MAP note 91 progress 399, completeness step H6z-5b): the hypothesis H of chk_hon
  (Pnp1747) asks, for every item i < n of the string, that its node field name the node of the list L
  and that the item be honest for the checker's pointer families and the checker's rebuilt start cf.
  The honest layout gives exactly this for the layout's pointer families and the true start g i
  (hon_allI, Pnp1727). When the two lists of families agree at every index (honI_congr, Pnp1749) and the
  rebuilt start agrees with the true one on the pc and the registers below T (hon_cf, Pnp1748), the
  hypothesis H holds (hon_items).

  hon_items.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1749
import found.Pnp1748
import found.Pnp1726

namespace Found.Pnp1750

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp744 (EqvK)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1438 (itemL)
open Found.Pnp1650 (HonI)
open Found.Pnp1726 (nthN)

theorem hon_items (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd ps' psPd' : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (C0' C1' Ps' K0' P1' P2' Hh' psO' psG' Q0' Q1' Cl' : Nat -> List Bool) (Pg : List IIns)
    (cf : Nat -> Cfg) (g : Nat -> Cfg) (Q n : Nat) (L : List Nat)
    (hok : Found.Pnp1256.ProgOK m xs Pg T) (eps : ps = ps') (epd : psPd = psPd')
    (e1 : forall r, C0 r = C0' r) (e2 : forall r, C1 r = C1' r) (e3 : forall r, Ps r = Ps' r)
    (e4 : forall r, K0 r = K0' r) (e5 : forall r, P1 r = P1' r) (e6 : forall r, P2 r = P2' r)
    (e7 : forall r, Hh r = Hh' r) (e8 : forall r, psO r = psO' r) (e9 : forall r, psG r = psG' r)
    (e10 : forall r, Q0 r = Q0' r) (e11 : forall r, Q1 r = Q1' r) (e12 : forall r, Cl r = Cl' r)
    (hA : forall i, i < n -> fN xs k (Q + i * itemL W T) W 0 = bitsW W (nthN L i + 1) /\
      HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg (Q + i * itemL W T) (g i))
    (he : forall i, i < n -> EqvK T (cf (Q + i * itemL W T)) (g i)) :
    forall i, i < n -> fN xs k (Q + i * itemL W T) W 0 = bitsW W (nthN L i + 1) /\
      HonI xs k s W T m b ps' psPd' C0' C1' Ps' K0' P1' P2' Hh' psO' psG' Q0' Q1' Cl' Pg (Q + i * itemL W T)
        (cf (Q + i * itemL W T)) := by
  intro i hi
  refine ⟨(hA i hi).1, ?_⟩
  have H2 := Found.Pnp1748.hon_cf xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg cf g Q n hok he
    (fun j hj => (hA j hj).2) i hi
  rw [← eps, ← epd]
  exact Found.Pnp1749.honI_congr xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl
    C0' C1' Ps' K0' P1' P2' Hh' psO' psG' Q0' Q1' Cl' Pg _ _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 H2

end Found.Pnp1750

#print axioms Found.Pnp1750.hon_items
