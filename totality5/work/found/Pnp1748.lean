/-
  T330 piece 1748. found/Pnp1748 -- honesty moves from the true start to the rebuilt start (route (a)-2,
  PNP_MAP note 91 progress 397, completeness step H6z-4d): agreement on the pc and the registers below T
  (EqvK, Pnp744) is symmetric (eqvK_symm). The hypothesis H of chk_hon (Pnp1747) asks that every item be
  honest (HonI, Pnp1650) for the checker's rebuilt configuration cf at the item; when each item is honest
  for the true start g i of its node and the rebuilt configuration agrees with g i on the pc and the
  registers below T (eqvK_chain, Pnp1744), the item is honest for the rebuilt one (hon_cf, through
  honI_start of Pnp1736, which needs the program closed under T, ProgOK of Pnp1256).

  eqvK_symm, hon_cf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1736
import found.Pnp1744

namespace Found.Pnp1748

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp744 (EqvK)
open Found.Pnp1438 (itemL)
open Found.Pnp1650 (HonI)

theorem eqvK_symm (T : Nat) (a b : Cfg) (h : EqvK T a b) : EqvK T b a :=
  ⟨h.1.symm, fun i hi => (h.2 i hi).symm⟩

theorem hon_cf (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool) (Pg : List IIns) (cf : Nat -> Cfg)
    (g : Nat -> Cfg) (Q n : Nat) (hok : Found.Pnp1256.ProgOK m xs Pg T)
    (he : forall i, i < n -> EqvK T (cf (Q + i * itemL W T)) (g i))
    (hh : forall i, i < n -> HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg (Q + i * itemL W T) (g i)) :
    forall i, i < n -> HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg (Q + i * itemL W T)
      (cf (Q + i * itemL W T)) :=
  fun i hi => Found.Pnp1736.honI_start xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg
    (Q + i * itemL W T) (g i) (cf (Q + i * itemL W T)) hok (eqvK_symm T _ _ (he i hi)) (hh i hi)

end Found.Pnp1748

#print axioms Found.Pnp1748.eqvK_symm
#print axioms Found.Pnp1748.hon_cf
