/-
  lib/NewtonDual345.lean — T46 shared library (G1052): Newton's inequalities at k = n−3, n−4, n−5 (for e_n ≠ 0).

  Lists l = [x₁, …, x_n] (pr = e_n, ef = e_{n−1}, eg = e_{n−2}, eh = e_{n−3} from LibNewtonLast / LibNewtonK2Dual):
    ei, ej, ek6          e_{n−4}, e_{n−5}, e_{n−6}
    e4_smul … e6_smul    e_k(x·l) = x^k e_k(l)
    e4_uu, e5_uu, e6_uu  e_k(uu l) = e_n^{k−1} e_{n−k}            (u_i = Π_{j≠i} x_j)
  Ordered commutative ring (YMChain.ORing), e_n ≠ 0:
    newton_dual3         for m + 3 numbers: 12(m+1) e_{n−2} e_{n−4} ≤ 9m e_{n−3}²
    newton_dual4         for m + 4 numbers: 20(m+1) e_{n−3} e_{n−5} ≤ 16m e_{n−4}²
    newton_dual5         for m + 5 numbers: 30(m+1) e_{n−4} e_{n−6} ≤ 25m e_{n−5}²
  (LibNewtonK3/K4/K5 applied to uu, then cancel e_n⁴, e_n⁶, e_n⁸.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK5
import lib.NewtonK2Dual
import lib.NewtonK3
import lib.NewtonK4

namespace LibNewtonDual345
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibNewtonK4Prep LibNewtonK5Prep LibNewtonLast LibNewtonK2Dual LibPascalLC

variable {R : Type} (K : CRing R)

def ei : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (ei l)) (eh K l)
def ej : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (ej l)) (ei K l)
def ek6 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (ek6 l)) (ej K l)

theorem e4_smul (x : R) : ∀ l : List R, e4 K (smul K x l) = K.mul (K.mul (K.mul x x) (K.mul x x)) (e4 K l)
  | [] => by show K.zero = K.mul (K.mul (K.mul x x) (K.mul x x)) K.zero; lib_ring
  | y :: l => by
    show K.add (K.mul (K.mul x y) (e3 K (smul K x l))) (e4 K (smul K x l))
      = K.mul (K.mul (K.mul x x) (K.mul x x)) (K.add (K.mul y (e3 K l)) (e4 K l))
    rw [e3_smul, e4_smul x l]; lib_ring

theorem e5_smul (x : R) : ∀ l : List R, e5 K (smul K x l) = K.mul (K.mul x (K.mul (K.mul x x) (K.mul x x))) (e5 K l)
  | [] => by show K.zero = K.mul (K.mul x (K.mul (K.mul x x) (K.mul x x))) K.zero; lib_ring
  | y :: l => by
    show K.add (K.mul (K.mul x y) (e4 K (smul K x l))) (e5 K (smul K x l))
      = K.mul (K.mul x (K.mul (K.mul x x) (K.mul x x))) (K.add (K.mul y (e4 K l)) (e5 K l))
    rw [e4_smul, e5_smul x l]; lib_ring

theorem e6_smul (x : R) : ∀ l : List R, e6 K (smul K x l) = K.mul (K.mul (K.mul x x) (K.mul (K.mul x x) (K.mul x x))) (e6 K l)
  | [] => by show K.zero = K.mul (K.mul (K.mul x x) (K.mul (K.mul x x) (K.mul x x))) K.zero; lib_ring
  | y :: l => by
    show K.add (K.mul (K.mul x y) (e5 K (smul K x l))) (e6 K (smul K x l))
      = K.mul (K.mul (K.mul x x) (K.mul (K.mul x x) (K.mul x x))) (K.add (K.mul y (e5 K l)) (e6 K l))
    rw [e5_smul, e6_smul x l]; lib_ring

theorem e4_uu : ∀ l : List R, e4 K (uu K l) = K.mul (K.mul (pr K l) (K.mul (pr K l) (pr K l))) (ei K l)
  | [] => by show K.zero = K.mul (K.mul K.one (K.mul K.one K.one)) K.zero; lib_ring
  | x :: l => by
    show K.add (K.mul (pr K l) (e3 K (smul K x (uu K l)))) (e4 K (smul K x (uu K l)))
      = K.mul (K.mul (K.mul x (pr K l)) (K.mul (K.mul x (pr K l)) (K.mul x (pr K l)))) (K.add (K.mul x (ei K l)) (eh K l))
    rw [e3_smul, e4_smul, e3_uu, e4_uu l]; lib_ring

theorem e5_uu : ∀ l : List R, e5 K (uu K l) = K.mul (K.mul (K.mul (pr K l) (pr K l)) (K.mul (pr K l) (pr K l))) (ej K l)
  | [] => by show K.zero = K.mul (K.mul (K.mul K.one K.one) (K.mul K.one K.one)) K.zero; lib_ring
  | x :: l => by
    show K.add (K.mul (pr K l) (e4 K (smul K x (uu K l)))) (e5 K (smul K x (uu K l)))
      = K.mul (K.mul (K.mul (K.mul x (pr K l)) (K.mul x (pr K l))) (K.mul (K.mul x (pr K l)) (K.mul x (pr K l)))) (K.add (K.mul x (ej K l)) (ei K l))
    rw [e4_smul, e5_smul, e4_uu, e5_uu l]; lib_ring

theorem e6_uu : ∀ l : List R, e6 K (uu K l) = K.mul (K.mul (pr K l) (K.mul (K.mul (pr K l) (pr K l)) (K.mul (pr K l) (pr K l)))) (ek6 K l)
  | [] => by show K.zero = K.mul (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul K.one K.one))) K.zero; lib_ring
  | x :: l => by
    show K.add (K.mul (pr K l) (e5 K (smul K x (uu K l)))) (e6 K (smul K x (uu K l)))
      = K.mul (K.mul (K.mul x (pr K l)) (K.mul (K.mul (K.mul x (pr K l)) (K.mul x (pr K l))) (K.mul (K.mul x (pr K l)) (K.mul x (pr K l))))) (K.add (K.mul x (ek6 K l)) (ej K l))
    rw [e5_smul, e6_smul, e5_uu, e6_uu l]; lib_ring

variable (O : ORing K)

include O in
theorem cube_ne_zero (t : R) (ht : t ≠ K.zero) : K.mul t (K.mul t t) ≠ K.zero := by
  intro e
  have e' : K.mul (K.mul t t) t = K.zero := by rw [show K.mul (K.mul t t) t = K.mul t (K.mul t t) by lib_ring]; exact e
  exact ht (O.pos_mul_eq_zero _ _ (LibNewtonK2.sq_nn K O t) (sq_ne_zero K O t ht) e')

/-- **Newton at k = n − 3** (e_n ≠ 0). -/
theorem newton_dual3 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 3) (hp : pr K l ≠ K.zero) :
    O.le (K.mul (K.mul (castN K 12) (K.add (castN K m) K.one)) (K.mul (eg K l) (ei K l)))
      (K.mul (K.mul (castN K 9) (castN K m)) (K.mul (eh K l) (eh K l))) := by
  have h := LibNewtonK3.newton_k3 K O h10 m (uu K l) (by rw [len_uu]; exact hl)
  rw [e2_uu, e3_uu, e4_uu] at h
  have q := sq_ne_zero K O _ (sq_ne_zero K O _ hp)
  apply O.pos_cancel _ _ _ (LibNewtonK2.sq_nn K O _) q
  exact congr_le K O (by lib_ring) (by lib_ring) h

/-- **Newton at k = n − 4** (e_n ≠ 0). -/
theorem newton_dual4 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 4) (hp : pr K l ≠ K.zero) :
    O.le (K.mul (K.mul (castN K 20) (K.add (castN K m) K.one)) (K.mul (eh K l) (ej K l)))
      (K.mul (K.mul (castN K 16) (castN K m)) (K.mul (ei K l) (ei K l))) := by
  have h := LibNewtonK4.newton_k4 K O h10 m (uu K l) (by rw [len_uu]; exact hl)
  rw [e3_uu, e4_uu, e5_uu] at h
  have q := sq_ne_zero K O _ (cube_ne_zero K O _ hp)
  apply O.pos_cancel _ _ _ (LibNewtonK2.sq_nn K O _) q
  exact congr_le K O (by lib_ring) (by lib_ring) h

/-- **Newton at k = n − 5** (e_n ≠ 0). -/
theorem newton_dual5 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 5) (hp : pr K l ≠ K.zero) :
    O.le (K.mul (K.mul (castN K 30) (K.add (castN K m) K.one)) (K.mul (ei K l) (ek6 K l)))
      (K.mul (K.mul (castN K 25) (castN K m)) (K.mul (ej K l) (ej K l))) := by
  have h := LibNewtonK5.newton_k5 K O h10 m (uu K l) (by rw [len_uu]; exact hl)
  rw [e4_uu, e5_uu, e6_uu] at h
  have q := sq_ne_zero K O _ (sq_ne_zero K O _ (sq_ne_zero K O _ hp))
  apply O.pos_cancel _ _ _ (LibNewtonK2.sq_nn K O _) q
  exact congr_le K O (by lib_ring) (by lib_ring) h

end LibNewtonDual345

#print axioms LibNewtonDual345.e6_uu
#print axioms LibNewtonDual345.newton_dual3
#print axioms LibNewtonDual345.newton_dual4
#print axioms LibNewtonDual345.newton_dual5

#print axioms LibNewtonDual345.e4_smul
#print axioms LibNewtonDual345.e5_smul
#print axioms LibNewtonDual345.e6_smul
#print axioms LibNewtonDual345.e4_uu
#print axioms LibNewtonDual345.e5_uu
#print axioms LibNewtonDual345.cube_ne_zero
