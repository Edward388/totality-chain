/-
  bsd/Box2.lean — T39 goal G906a4-3d2f-5c4: the empty box for n = 2. With c = 8·2⁴ = 128 and N = 2 the bound of
  bsd/NoPoint3 is B = (2c)²·2(N² + 1)N² = 2621440 < 1620², and 1619 < 41²; the enumeration allU 2 40 1619 is the
  chunks bsd/Box2C0–C8 joined by Box2Defs.allU_ext.
    chk0, chkU, box2
  Lean 4 core plus bsd/Box2C0–C8.
-/
import bsd.Box2C0
import bsd.Box2C1
import bsd.Box2C2
import bsd.Box2C3
import bsd.Box2C4
import bsd.Box2C5
import bsd.Box2C6
import bsd.Box2C7
import bsd.Box2C8

namespace Box2
open HalfDesc BoxN Box2Defs

theorem chk0 : allU 2 40 0 = true := rfl

theorem chkU : allU 2 40 1619 = true :=
  allU_ext 2 40 1600 19 (allU_ext 2 40 1400 200 (allU_ext 2 40 1200 200 (allU_ext 2 40 1000 200
    (allU_ext 2 40 800 200 (allU_ext 2 40 600 200 (allU_ext 2 40 400 200 (allU_ext 2 40 200 200
      (allU_ext 2 40 0 200 chk0 Box2C0.chk) Box2C1.chk) Box2C2.chk) Box2C3.chk) Box2C4.chk) Box2C5.chk)
      Box2C6.chk) Box2C7.chk) Box2C8.chk

/-- **n = 2: no reduced point with v ≠ 0 and μ ≤ 2621440.** -/
theorem box2 (Q : Pt) (hQ : NT 2 Q) (hm : mu Q ≤ 2621440) : False :=
  box 2 2621440 1619 1619 40 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    chkU Q hQ hm

end Box2

#print axioms Box2.chk0
#print axioms Box2.chkU
#print axioms Box2.box2
