/-
  T330 piece 1749. found/Pnp1749 -- honesty depends on the pointer families only through their values
  (route (a)-2, PNP_MAP note 91 progress 398, completeness step H6z-5a): the honest item property HonI
  (Pnp1650) takes twelve pointer families (the record, readout and check pointers of the registers). It
  reads them only at register indices: the record answers allA (Pnp1431) at r < n, and the readout checks
  coRd (Pnp1596) and okOC (Pnp1361) at r < T. So two lists of families that agree at every index give
  the same honest items (honI_congr). This lets the honest layout of hon_allI (Pnp1727), whose families
  are bin Lp (i B + offset), be used for a checker whose families are given in another form (for
  example both claim pointers of register r drawn from one list Wps at 2 r and 2 r + 1).

  allA_congr, honI_congr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1650

namespace Found.Pnp1749

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp1431 (allA accR)
open Found.Pnp1650 (HonI)

theorem allA_congr (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat)
    (C0 C1 Ps K0 P1 P2 Hh C0' C1' Ps' K0' P1' P2' Hh' : Nat -> List Bool)
    (e1 : forall r, C0 r = C0' r) (e2 : forall r, C1 r = C1' r) (e3 : forall r, Ps r = Ps' r)
    (e4 : forall r, K0 r = K0' r) (e5 : forall r, P1 r = P1' r) (e6 : forall r, P2 r = P2' r)
    (e7 : forall r, Hh r = Hh' r) :
    forall n, allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n = allA xs k s W jv P C0' C1' Ps' K0' P1' P2' Hh' n
  | 0 => rfl
  | n + 1 => by
    show (allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n && accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n) =
      (allA xs k s W jv P C0' C1' Ps' K0' P1' P2' Hh' n && accR xs k s W jv P C0' C1' Ps' K0' P1' P2' Hh' n)
    rw [allA_congr xs k s W jv P C0 C1 Ps K0 P1 P2 Hh C0' C1' Ps' K0' P1' P2' Hh' e1 e2 e3 e4 e5 e6 e7 n]
    unfold accR
    rw [e1 n, e2 n, e3 n, e4 n, e5 n, e6 n, e7 n]

theorem honI_congr (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (C0' C1' Ps' K0' P1' P2' Hh' psO' psG' Q0' Q1' Cl' : Nat -> List Bool) (Pg : List IIns) (Q : Nat) (c : Cfg)
    (e1 : forall r, C0 r = C0' r) (e2 : forall r, C1 r = C1' r) (e3 : forall r, Ps r = Ps' r)
    (e4 : forall r, K0 r = K0' r) (e5 : forall r, P1 r = P1' r) (e6 : forall r, P2 r = P2' r)
    (e7 : forall r, Hh r = Hh' r) (e8 : forall r, psO r = psO' r) (e9 : forall r, psG r = psG' r)
    (e10 : forall r, Q0 r = Q0' r) (e11 : forall r, Q1 r = Q1' r) (e12 : forall r, Cl r = Cl' r)
    (h : HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c) :
    HonI xs k s W T m b ps psPd C0' C1' Ps' K0' P1' P2' Hh' psO' psG' Q0' Q1' Cl' Pg Q c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  refine ⟨a1, a2, a3, ?_, a5, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← allA_congr xs k s W _ _ C0 C1 Ps K0 P1 P2 Hh C0' C1' Ps' K0' P1' P2' Hh' e1 e2 e3 e4 e5 e6 e7 T]
    exact a4
  · have q := a6 r hr
    unfold Found.Pnp1596.coRd at q
    unfold Found.Pnp1596.coRd
    rw [← e10 r, ← e11 r, ← e12 r]
    exact q
  · rw [← e8 r, ← e9 r]
    exact a7 r hr

end Found.Pnp1749

#print axioms Found.Pnp1749.allA_congr
#print axioms Found.Pnp1749.honI_congr
