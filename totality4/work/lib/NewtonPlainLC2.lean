/-
  lib/NewtonPlainLC2.lean — T46 shared library (G1054): plain log-concavity at the top indices.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0, no sign assumptions (pr = e_n, ef = e_{n−1}, …):
    plain_last       e_{n−2} e_n ≤ e_{n−1}²                                    (any list)
    plain_dual2      e_{n−3} e_{n−1} ≤ e_{n−2}²   if e_n ≠ 0 or 0 ∈ l
    plain_dual3/4/5  e_{n−k−1} e_{n−k+1} ≤ e_{n−k}² (k = 3, 4, 5)   if e_n ≠ 0
  From LibNewtonLast, LibNewtonK2Dual/K2Zero, LibNewtonDual345 and LibNewtonPlainLC.lc_of.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonPlainLC
import lib.NewtonDual345
import lib.NewtonK2Zero

namespace LibNewtonPlainLC2
open DetChain LibRing YMChain LibNewtonLast LibNewtonK2Dual LibNewtonK2Zero LibNewtonDual345 LibNewtonPlainLC LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R) (O : ORing K)

theorem plain_last (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 1) :
    O.le (K.mul (eg K l) (pr K l)) (K.mul (ef K l) (ef K l)) :=
  lc_of K O _ _ _ _ (coef_nonneg K O 2 m) (coef_ne_zero K O h10 1 m)
    (coef_le K O 2 1 1 m (by lib_ring)) (LibNewtonK2.sq_nn K O _)
    (congr_le K O (show K.mul (castN K (m + 1)) (K.add (K.mul (pr K l) (eg K l)) (K.mul (pr K l) (eg K l)))
        = K.mul (K.mul (castN K 2) (K.add (castN K m) K.one)) (K.mul (eg K l) (pr K l)) by
          show K.mul (K.add K.one (castN K m)) _ = _; lib_ring)
      (show K.mul (castN K m) (K.mul (ef K l) (ef K l)) = K.mul (K.mul (castN K 1) (castN K m)) (K.mul (ef K l) (ef K l)) by lib_ring)
      (newton_last K O m l hl))

theorem plain_dual2 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 2) (hp : pr K l ≠ K.zero) :
    O.le (K.mul (ef K l) (eh K l)) (K.mul (eg K l) (eg K l)) :=
  lc_of K O _ _ _ _ (coef_nonneg K O 3 m) (coef_ne_zero K O h10 2 m)
    (coef_le K O 3 2 1 m (by lib_ring)) (LibNewtonK2.sq_nn K O _) (newton_dual2 K O h10 m l hl hp)

theorem plain_dual2_zero (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 2) (h0 : K.zero ∈ l) :
    O.le (K.mul (ef K l) (eh K l)) (K.mul (eg K l) (eg K l)) :=
  lc_of K O _ _ _ _ (coef_nonneg K O 3 m) (coef_ne_zero K O h10 2 m)
    (coef_le K O 3 2 1 m (by lib_ring)) (LibNewtonK2.sq_nn K O _) (newton_dual2_zero K O m l hl h0)

theorem plain_dual3 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 3) (hp : pr K l ≠ K.zero) :
    O.le (K.mul (eg K l) (ei K l)) (K.mul (eh K l) (eh K l)) :=
  lc_of K O _ _ _ _ (coef_nonneg K O 12 m) (coef_ne_zero K O h10 11 m)
    (coef_le K O 12 9 3 m (by lib_ring)) (LibNewtonK2.sq_nn K O _) (newton_dual3 K O h10 m l hl hp)

theorem plain_dual4 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 4) (hp : pr K l ≠ K.zero) :
    O.le (K.mul (eh K l) (ej K l)) (K.mul (ei K l) (ei K l)) :=
  lc_of K O _ _ _ _ (coef_nonneg K O 20 m) (coef_ne_zero K O h10 19 m)
    (coef_le K O 20 16 4 m (by lib_ring)) (LibNewtonK2.sq_nn K O _) (newton_dual4 K O h10 m l hl hp)

theorem plain_dual5 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 5) (hp : pr K l ≠ K.zero) :
    O.le (K.mul (ei K l) (ek6 K l)) (K.mul (ej K l) (ej K l)) :=
  lc_of K O _ _ _ _ (coef_nonneg K O 30 m) (coef_ne_zero K O h10 29 m)
    (coef_le K O 30 25 5 m (by lib_ring)) (LibNewtonK2.sq_nn K O _) (newton_dual5 K O h10 m l hl hp)

end LibNewtonPlainLC2

#print axioms LibNewtonPlainLC2.plain_last
#print axioms LibNewtonPlainLC2.plain_dual2_zero
#print axioms LibNewtonPlainLC2.plain_dual5

#print axioms LibNewtonPlainLC2.plain_dual2
#print axioms LibNewtonPlainLC2.plain_dual3
#print axioms LibNewtonPlainLC2.plain_dual4
