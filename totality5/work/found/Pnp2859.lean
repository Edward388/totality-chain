/-
  T330 piece 2859. found/Pnp2859 -- H67 path (i), piece K6f-24e-2: the table length enters the decider's size
  linearly. With ly + 1 = 2^(n+1) points, szF n s0 e eP eB ly 0 <= (ly + 1) * Gf n s0 e eP eB (szF_lin), where Gf
  does not involve the table length. The identity is proved once with atoms (lin_le) and then instantiated.
    * lin_le, Gf, szF_lin.
  CIC dependence: none.
-/
import found.Pnp2853
import lib.Semi
namespace Found.Pnp2859
set_option autoImplicit false
open Found.Pnp2853 (Lv t0v Mv hhv kkv QBv SCv szF)

/-- The atomic form: a size linear in the table length. -/
theorem lin_le (ly T X Y N1 L A B D E F : Nat) :
    0 + T * ((ly + 1) * X + ly * Y + N1 + 3 * (ly + 1)) + L * (A + 1 + B + 1) + (ly + 1) * D +
      (((ly + 1) * N1 + N1) + (3 * (ly + 1) + 1)) + (E + 1) + F ≤
    (ly + 1) * (T * (X + Y + N1 + 3) + L * (A + 1 + B + 1) + D + N1 + N1 + 3 + 1 + (E + 1) + F) := by
  have e : 0 + T * ((ly + 1) * X + ly * Y + N1 + 3 * (ly + 1)) + L * (A + 1 + B + 1) + (ly + 1) * D +
      (((ly + 1) * N1 + N1) + (3 * (ly + 1) + 1)) + (E + 1) + F +
      (T * (Y + ly * N1) + ly * (L * (A + 1 + B + 1)) + ly * N1 + ly + ly * (E + 1) + ly * F) =
    (ly + 1) * (T * (X + Y + N1 + 3) + L * (A + 1 + B + 1) + D + N1 + N1 + 3 + 1 + (E + 1) + F) := by lib_nat
  rw [<- e]
  exact Nat.le_add_right _ _

/-- The size factor of the decider that does not involve the table length. -/
def Gf (n s0 : Nat) (e eP eB : Found.Pnp3.PE) : Nat :=
  t0v n s0 * ((n + 2 + (Mv n s0 * (kkv n s0 * (QBv n s0 + 1 + SCv e n s0) + (kkv n s0 + 1) * (3 * (hhv n s0 + 1))) +
      (Mv n s0 + 1) * (3 * (Mv n s0 + 1)))) + (3 * Mv n s0 + 1 + (4 * (Mv n s0 + 1) + 4 * (n + 1))) + (n + 1) + 3) +
    Lv n s0 * (Found.Pnp2763.pLen n (Lv n s0) (Found.Pnp2684.qlen n (t0v n s0)) + 1 +
      Found.Pnp3.pe eP (Found.Pnp2763.pLen n (Lv n s0) (Found.Pnp2684.qlen n (t0v n s0))) + 1) +
    ((n + 1) + (n + 1) + (Lv n s0 + 2) + 1 + Found.Pnp3.pe eB ((n + 1) + (n + 1) + (Lv n s0 + 2)) + 4) + (n + 1) + (n + 1) + 3 + 1 +
    (Found.Pnp2763.pLen n (Lv n s0) (Found.Pnp2684.qlen n (t0v n s0 + 1)) + 1) +
    Found.Pnp3.pe eP (Found.Pnp2763.pLen n (Lv n s0) (Found.Pnp2684.qlen n (t0v n s0 + 1)))

/-- **The decider's size is (table length) times Gf.** -/
theorem szF_lin (n s0 : Nat) (e eP eB : Found.Pnp3.PE) (ly : Nat) (hly : ly + 1 = 2 ^ (n + 1)) :
    szF n s0 e eP eB ly 0 ≤ (ly + 1) * Gf n s0 e eP eB := by
  unfold szF
  rw [<- hly]
  exact lin_le ly _ _ _ (n + 1) _ _ _ _ _ _

end Found.Pnp2859

#print axioms Found.Pnp2859.lin_le
#print axioms Found.Pnp2859.szF_lin
