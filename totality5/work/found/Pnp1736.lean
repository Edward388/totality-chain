/-
  T330 piece 1736. found/Pnp1736 -- the honest item condition depends on the start only through the run
  (route (a)-2, PNP_MAP note 91 progress 385, completeness step H6z-3a): HonI (Pnp1650) reads the start
  configuration c only through the block run irunW m xs Pg b c, its end pc and its registers r < T. So
  when two starts give runs with the same pc and registers below T, HonI moves from one to the other
  (honI_eqv); when the program touches only registers below T (ProgOK) and the two starts agree on the
  pc and the registers below T (EqvK), the runs agree (run_eqvK, Pnp1256) and HonI moves (honI_start).
  This carries the honest item condition proved for the true start tops sz (St v) (hon_allI, Pnp1727)
  to the start rebuilt by the checker from the cells, which agrees with it on the pc and the registers
  below T (win_ok, Pnp1257).

  honI_eqv, honI_start.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1650
import found.Pnp1256

namespace Found.Pnp1736

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp744 (EqvK)
open Found.Pnp1237 (irunW)
open Found.Pnp1650 (HonI)

theorem honI_eqv (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool) (Pg : List IIns) (Q : Nat) (c d : Cfg)
    (he : EqvK T (irunW m xs Pg b c) (irunW m xs Pg b d))
    (h : HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c) :
    HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  refine ⟨a1, a2, a3, a4, ?_, a6, fun r hr => ?_⟩
  · rw [<- he.1]; exact a5
  · rw [<- he.2 r hr]; exact a7 r hr

theorem honI_start (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool) (Pg : List IIns) (Q : Nat) (c d : Cfg)
    (hok : Found.Pnp1256.ProgOK m xs Pg T) (he : EqvK T c d)
    (h : HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c) :
    HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q d :=
  honI_eqv xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c d
    (Found.Pnp1256.run_eqvK m xs Pg T hok b c d he) h

end Found.Pnp1736

#print axioms Found.Pnp1736.honI_eqv
#print axioms Found.Pnp1736.honI_start
