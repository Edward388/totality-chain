/-
  ym/GTail — T45, G56e-4b: power decay bounds for the Gaussian tail of the weight sum F (x = 1 − y, 0 ≤ y ≤ 1):
    lin_dec   y^m·(1 + m x) ≤ 1
    quad_dec  y^m·(1 + m x + C(m,2) x²) ≤ 1          (C(m,2) = Bonf3.b2 m)
  Proof: f(m+1) = y·f(m) + y^{m+1}·(x + m x²) and y^{m+1}(1 + m x) ≤ 1 (from y^m(1+mx) ≤ 1, y ≤ 1).
  Lean 4 core only, no axioms.
-/
import ym.Bonf3

namespace GTail

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem lin_dec (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) :
    ∀ m, O.le (K.mul (pwR K y m) (K.add K.one (K.mul (cN K m) (K.add K.one (K.neg y))))) K.one
  | 0 => by
    refine N0Close.le_eq K O _ _ ?_
    show K.mul K.one (K.add K.one (K.mul K.zero (K.add K.one (K.neg y)))) = K.one
    lib_ring
  | m + 1 => by
    have ih := lin_dec h1 y hy0 hy1 m
    have p1 := Tail.pw_le_one K O h1 y hy0 hy1 (m + 1)
    have x0 := AltSum.le_sub K O _ _ hy1
    -- y·f(m) ≤ y, x·y^{m+1} ≤ x
    have a := N0CellC.mul_le_l K O _ _ y hy0 ih
    have b := N0CellC.mul_le_l K O _ _ (K.add K.one (K.neg y)) x0 p1
    have s := O.add_le_add _ _ _ _ a b
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · show K.mul (K.mul (pwR K y m) y) (K.add K.one (K.mul (cN K (m + 1)) (K.add K.one (K.neg y)))) = _
      rw [SU2Char.cN_add K m 1]
      have c1 : cN K 1 = K.one := by unfold cN; lib_ring
      rw [c1]
      show _ = K.add (K.mul y (K.mul (pwR K y m) (K.add K.one (K.mul (cN K m) (K.add K.one (K.neg y))))))
        (K.mul (K.add K.one (K.neg y)) (K.mul (pwR K y m) y))
      generalize pwR K y m = P; generalize cN K m = n
      lib_ring
    · lib_ring

theorem quad_dec (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) :
    ∀ m, O.le (K.mul (pwR K y m) (K.add (K.add K.one (K.mul (cN K m) (K.add K.one (K.neg y))))
      (K.mul (cN K (Bonf3.b2 m)) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y)))))) K.one
  | 0 => by
    refine N0Close.le_eq K O _ _ ?_
    show K.mul K.one (K.add (K.add K.one (K.mul K.zero (K.add K.one (K.neg y))))
      (K.mul K.zero (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))))) = K.one
    lib_ring
  | m + 1 => by
    have ih := quad_dec h1 y hy0 hy1 m
    have l := lin_dec K O h1 y hy0 hy1 m
    have x0 := AltSum.le_sub K O _ _ hy1
    -- y^{m+1}(1 + m x) ≤ 1
    have l1 := O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ y hy0 l) (O.le_trans _ _ _ (N0Close.le_eq K O (K.mul y K.one) y (by lib_ring)) hy1)
    have a := N0CellC.mul_le_l K O _ _ y hy0 ih
    have b := N0CellC.mul_le_l K O _ _ (K.add K.one (K.neg y)) x0 l1
    have s := O.add_le_add _ _ _ _ a b
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · show K.mul (K.mul (pwR K y m) y) (K.add (K.add K.one (K.mul (cN K (m + 1)) (K.add K.one (K.neg y))))
        (K.mul (cN K (Bonf3.b2 m + m)) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))))) = _
      rw [SU2Char.cN_add K m 1, SU2Char.cN_add K (Bonf3.b2 m) m]
      have c1 : cN K 1 = K.one := by unfold cN; lib_ring
      rw [c1]
      generalize pwR K y m = P; generalize cN K m = n; generalize cN K (Bonf3.b2 m) = u
      lib_ring
    · lib_ring

end GTail

#print axioms GTail.lin_dec
#print axioms GTail.quad_dec
