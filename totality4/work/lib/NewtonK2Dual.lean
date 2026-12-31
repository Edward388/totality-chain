/-
  lib/NewtonK2Dual.lean — T46 shared library (G1036): Newton's inequality at k = n − 2 (for e_n ≠ 0).

  Lists l = [x₁, …, x_n] (pr = e_n, ef = e_{n−1}, eg = e_{n−2} from LibNewtonLast):
    eh             e_{n−3}
    e3_smul        e₃(x·l) = x³ e₃(l)
    e3_uu          e₃(uu l) = e_n² e_{n−3}
  Ordered commutative ring (YMChain.ORing):
    sq_ne_zero     t ≠ 0 ⇒ t² ≠ 0
    newton_dual2   for m + 2 numbers with e_n ≠ 0: 3(m+1) e_{n−1} e_{n−3} ≤ 2m e_{n−2}²
                   (LibNewtonK2.newton_k2 applied to uu, then cancel e_n²)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK2
import lib.NewtonLast

namespace LibNewtonK2Dual
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonLast LibPascalLC

variable {R : Type} (K : CRing R)

def eh : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (eh l)) (eg K l)

theorem e3_smul (x : R) : ∀ l : List R, e3 K (smul K x l) = K.mul (K.mul x (K.mul x x)) (e3 K l)
  | [] => by show K.zero = K.mul (K.mul x (K.mul x x)) K.zero; lib_ring
  | y :: l => by
    show K.add (K.mul (K.mul x y) (e2 K (smul K x l))) (e3 K (smul K x l))
      = K.mul (K.mul x (K.mul x x)) (K.add (K.mul y (e2 K l)) (e3 K l))
    rw [e2_smul, e3_smul x l]; lib_ring

theorem e3_uu : ∀ l : List R, e3 K (uu K l) = K.mul (K.mul (pr K l) (pr K l)) (eh K l)
  | [] => by show K.zero = K.mul (K.mul K.one K.one) K.zero; lib_ring
  | x :: l => by
    show K.add (K.mul (pr K l) (e2 K (smul K x (uu K l)))) (e3 K (smul K x (uu K l)))
      = K.mul (K.mul (K.mul x (pr K l)) (K.mul x (pr K l))) (K.add (K.mul x (eh K l)) (eg K l))
    rw [e2_smul, e3_smul, e2_uu, e3_uu l]; lib_ring

variable (O : ORing K)

include O in
theorem sq_ne_zero (t : R) (ht : t ≠ K.zero) : K.mul t t ≠ K.zero := by
  intro e
  cases O.le_total K.zero t with
  | inl h => exact ht (O.pos_mul_eq_zero _ _ h ht e)
  | inr h =>
    have hn : O.le K.zero (K.neg t) :=
      congr_le K O (show K.add t (K.neg t) = K.zero by lib_ring) (show K.add K.zero (K.neg t) = K.neg t by lib_ring)
        (O.add_le_add _ _ _ _ h (O.le_refl (K.neg t)))
    have hn0 : K.neg t ≠ K.zero := fun h0 => ht (by rw [show t = K.neg (K.neg t) by lib_ring, h0]; lib_ring)
    have e' : K.mul (K.neg t) (K.neg t) = K.zero := by rw [show K.mul (K.neg t) (K.neg t) = K.mul t t by lib_ring]; exact e
    exact hn0 (O.pos_mul_eq_zero _ _ hn hn0 e')

/-- **Newton's inequality at k = n − 2** (e_n ≠ 0): 3(m+1) e_{n−1} e_{n−3} ≤ 2m e_{n−2}² for m + 2 numbers. -/
theorem newton_dual2 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 2) (hp : pr K l ≠ K.zero) :
    O.le (K.mul (K.mul (castN K 3) (K.add (castN K m) K.one)) (K.mul (ef K l) (eh K l)))
      (K.mul (K.mul (castN K 2) (castN K m)) (K.mul (eg K l) (eg K l))) := by
  have h := newton_k2 K O h10 m (uu K l) (by rw [len_uu]; exact hl)
  rw [s1_uu, e2_uu, e3_uu] at h
  apply O.pos_cancel _ _ (K.mul (pr K l) (pr K l)) (sq_nn K O _) (sq_ne_zero K O _ hp)
  exact congr_le K O (by lib_ring) (by lib_ring) h

end LibNewtonK2Dual

#print axioms LibNewtonK2Dual.e3_uu
#print axioms LibNewtonK2Dual.sq_ne_zero
#print axioms LibNewtonK2Dual.newton_dual2

#print axioms LibNewtonK2Dual.e3_smul
