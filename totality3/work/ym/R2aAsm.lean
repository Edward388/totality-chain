/-
  ym/R2aAsm — T45, G56e-4b5 [T1] (R2a-6): the order bookkeeping that turns the certificate inequality into the
  window bound.  With P = T6u·(u12·T6x), uu = u10·u12, c = 720²:
      br_nn   0 ≤ L6u·L6x·Br + c·uu·SL,  SL ≤ 0,  L6u·L6x > 0          ⇒  0 ≤ Br
      asm     Br + u10·(z·SL) ≤ A,  0 ≤ L6u ≤ T6u,  0 ≤ L6x ≤ u12·T6x,  0 ≤ z,  z·(T6u·T6x) ≤ c,
              0 ≤ L6u·L6x·Br + c·uu·SL,  SL ≤ 0,  L6u·L6x > 0,  P > 0    ⇒  0 ≤ A
  Lean 4 core only, no axioms.
-/
import ym.R2aT6
import ym.R2aAbs
import ym.B2Box

namespace R2aAsm

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- m ≤ 0, X ≤ Y ⇒ m·Y ≤ m·X -/
theorem np_mul (m X Y : R) (hm : O.le m K.zero) (hXY : O.le X Y) : O.le (K.mul m Y) (K.mul m X) := by
  have nm : O.le K.zero (K.neg m) :=
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (R2aAbs.negle K O _ _ hm)
  have t := PolyMono.mul_le_left K O (K.neg m) _ _ nm hXY
  have s := O.add_le_add _ _ _ _ t (O.le_refl (K.add (K.mul m Y) (K.mul m X)))
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))

/-- X ≤ 0 and 0 ≤ Y + X ⇒ 0 ≤ Y -/
theorem drop_np (X Y : R) (hX : O.le X K.zero) (h : O.le K.zero (K.add Y X)) : O.le K.zero Y := by
  have s := O.add_le_add _ _ _ _ h (R2aAbs.negle K O _ _ hX)
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))

theorem br_nn (L6u L6x Br c uu SL : R) (hc : O.le K.zero (K.mul c uu)) (hSL : O.le SL K.zero)
    (hL : YMChain.Pos K O (K.mul L6u L6x))
    (hΦ : O.le K.zero (K.add (K.mul (K.mul L6u L6x) Br) (K.mul (K.mul c uu) SL))) : O.le K.zero Br := by
  have t : O.le (K.mul (K.mul c uu) SL) K.zero :=
    O.le_trans _ _ _ (PolyMono.mul_le_left K O _ _ _ hc hSL) (N0Close.le_eq K O _ _ (by lib_ring))
  exact B2Box.nn_cancel K O _ _ hL (drop_np K O _ _ t hΦ)

theorem asm (A Br z SL u10 u12 L6u L6x T6u T6x c : R) (hu10 : O.le K.zero u10) (hu12 : O.le K.zero u12)
    (hc : O.le K.zero c)
    (hA : O.le (K.add Br (K.mul u10 (K.mul z SL))) A)
    (hLu : O.le K.zero L6u) (hLuT : O.le L6u T6u) (hLx : O.le K.zero L6x) (hLxT : O.le L6x (K.mul u12 T6x))
    (hz : O.le K.zero z) (hzT : O.le (K.mul z (K.mul T6u T6x)) c)
    (hΦ : O.le K.zero (K.add (K.mul (K.mul L6u L6x) Br) (K.mul (K.mul c (K.mul u10 u12)) SL)))
    (hSL : O.le SL K.zero) (hL : YMChain.Pos K O (K.mul L6u L6x))
    (hP : YMChain.Pos K O (K.mul T6u (K.mul u12 T6x))) : O.le K.zero A := by
  have huu : O.le K.zero (K.mul u10 u12) := O.mul_nonneg _ _ hu10 hu12
  have hBr := br_nn K O L6u L6x Br c (K.mul u10 u12) SL (O.mul_nonneg _ _ hc huu) hSL hL hΦ
  -- P·Br ≥ L6u·L6x·Br
  have p1 := (R2aT6.pm K O _ _ _ _ hLu hLuT hLx hLxT).1
  have s1 := O.mul_le_mul_right _ _ Br p1 hBr
  -- P·(u10·(z·SL)) = (uu·SL)·(z·T6u·T6x) ≥ (uu·SL)·c
  have mSL : O.le (K.mul (K.mul u10 u12) SL) K.zero :=
    O.le_trans _ _ _ (PolyMono.mul_le_left K O _ _ _ huu hSL) (N0Close.le_eq K O _ _ (by lib_ring))
  have s2 := np_mul K O _ _ _ mSL hzT
  -- P·A ≥ P·Br + P·(u10 z SL)
  have s3 := PolyMono.mul_le_left K O (K.mul T6u (K.mul u12 T6x)) _ _ hP.1 hA
  have s4 := O.add_le_add _ _ _ _ s1 s2
  have s5 : O.le K.zero (K.mul (K.mul T6u (K.mul u12 T6x)) A) :=
    O.le_trans _ _ _ hΦ (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s4
      (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) s3)))
  exact B2Box.nn_cancel K O _ _ hP s5

end R2aAsm

#print axioms R2aAsm.np_mul
#print axioms R2aAsm.drop_np
#print axioms R2aAsm.br_nn
#print axioms R2aAsm.asm
