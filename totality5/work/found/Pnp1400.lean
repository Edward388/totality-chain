/-
  T330 piece 1400. found/Pnp1400 -- the window check computed on the tape gives winOk (route (a)-2,
  step (viii), PNP_MAP note 91 progress 78): winP is the conjunction of the three Booleans computed by
  the gadgets Sk0At (skP0, Pnp1398), Sk1At (skP1, Pnp1399) and CntAt (cntP, Pnp1396); with the flag
  and bit registers non-empty, winP_ok gives the window field check winOk of Pnp1383 (through
  skP0_ok, skP1_ok and cntP_eq), so fld_win applies to what the tape accepts).

  winP; winP_ok.
    * winP; winP_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1399

namespace Found.Pnp1400

open Found.Pnp1380 (andT)
open Found.Pnp1383 (winOk)
open Found.Pnp1392 (cntP)
open Found.Pnp1398 (skP0)
open Found.Pnp1399 (skP1)

def winP (F0 D0 F1 D1 low hi hi0 hi1 k0 k1 n1 n2 g g3 lb : List Bool) : Bool :=
  skP0 F0 D0 hi0 hi low k0 && skP1 F1 D1 hi hi1 low k1 && cntP low n1 n2 g g3 lb

theorem winP_ok (f0 d0 f1 d1 : Bool) (r0 q0 r1 q1 low hi hi0 hi1 k0 k1 n1 n2 g g3 lb : List Bool)
    (h : winP (f0 :: r0) (d0 :: q0) (f1 :: r1) (d1 :: q1) low hi hi0 hi1 k0 k1 n1 n2 g g3 lb = true) :
    winOk f0 f1 low hi hi0 hi1 k0 k1 n1 n2 g g3 lb d0 d1 = true := by
  have a1 := andT _ _ h
  have a2 := andT _ _ a1.1
  show (Found.Pnp1381.skOk0 f0 hi0 hi k0 low d0 && Found.Pnp1380.skOk1 f1 hi hi1 k1 d1 low.length &&
    Found.Pnp1382.cntOk low n1 n2 g g3 lb low.length) = true
  rw [Found.Pnp1398.skP0_ok f0 r0 d0 q0 hi0 hi low k0 a2.1, Found.Pnp1399.skP1_ok f1 r1 d1 q1 hi hi1 low k1 a2.2,
    <- Found.Pnp1392.cntP_eq, a1.2]; rfl

end Found.Pnp1400

#print axioms Found.Pnp1400.winP_ok
