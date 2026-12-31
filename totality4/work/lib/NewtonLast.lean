/-
  lib/NewtonLast.lean — T46 shared library (G1033): Newton's last inequality for any number of variables.

  Commutative ring, lists l = [x₁, …, x_n]:
    pr l = e_n,  ef l = e_{n−1},  eg l = e_{n−2}           (top elementary symmetric polynomials, by recursion)
    uu l = [Π_{j≠1} x_j, …, Π_{j≠n} x_j]
    s1_uu          Σ uu = e_{n−1}
    e2_uu          e₂(uu) = e_n · e_{n−2}
  Ordered commutative ring (YMChain.ORing), no sign assumptions:
    newton_last    for n = m + 1 numbers: 2(m+1) e_{n−2} e_n ≤ m e_{n−1}²
                   (LibNewtonK1.newton_k1 applied to uu)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK1

namespace LibNewtonLast
open DetChain LibRing YMChain LibNewtonK1

variable {R : Type} (K : CRing R)

def pr : List R → R
  | [] => K.one
  | x :: l => K.mul x (pr l)

def ef : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (ef l)) (pr K l)

def eg : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (eg l)) (ef K l)

def smul (x : R) : List R → List R
  | [] => []
  | y :: l => K.mul x y :: smul x l

def uu : List R → List R
  | [] => []
  | x :: l => pr K l :: smul K x (uu l)

theorem len_smul (x : R) : ∀ l : List R, (smul K x l).length = l.length
  | [] => rfl
  | _ :: l => by show (smul K x l).length + 1 = l.length + 1; rw [len_smul x l]

theorem len_uu : ∀ l : List R, (uu K l).length = l.length
  | [] => rfl
  | x :: l => by show (smul K x (uu K l)).length + 1 = l.length + 1; rw [len_smul, len_uu l]

theorem s1_smul (x : R) : ∀ l : List R, s1 K (smul K x l) = K.mul x (s1 K l)
  | [] => by show K.zero = K.mul x K.zero; lib_ring
  | y :: l => by
    show K.add (K.mul x y) (s1 K (smul K x l)) = K.mul x (K.add y (s1 K l))
    rw [s1_smul x l]; lib_ring

theorem e2_smul (x : R) : ∀ l : List R, e2 K (smul K x l) = K.mul (K.mul x x) (e2 K l)
  | [] => by show K.zero = K.mul (K.mul x x) K.zero; lib_ring
  | y :: l => by
    show K.add (K.mul (K.mul x y) (s1 K (smul K x l))) (e2 K (smul K x l))
      = K.mul (K.mul x x) (K.add (K.mul y (s1 K l)) (e2 K l))
    rw [s1_smul K x l, e2_smul x l]; lib_ring

theorem s1_uu : ∀ l : List R, s1 K (uu K l) = ef K l
  | [] => rfl
  | x :: l => by
    show K.add (pr K l) (s1 K (smul K x (uu K l))) = K.add (K.mul x (ef K l)) (pr K l)
    rw [s1_smul, s1_uu l]; lib_ring

theorem e2_uu : ∀ l : List R, e2 K (uu K l) = K.mul (pr K l) (eg K l)
  | [] => by show K.zero = K.mul K.one K.zero; lib_ring
  | x :: l => by
    show K.add (K.mul (pr K l) (s1 K (smul K x (uu K l)))) (e2 K (smul K x (uu K l)))
      = K.mul (K.mul x (pr K l)) (K.add (K.mul x (eg K l)) (ef K l))
    rw [s1_smul, e2_smul, s1_uu K l, e2_uu l]; lib_ring

variable (O : ORing K)

/-- **Newton's last inequality**: for m + 1 numbers, 2(m+1) e_{n−2} e_n ≤ m e_{n−1}². -/
theorem newton_last (m : Nat) (l : List R) (hl : l.length = m + 1) :
    O.le (K.mul (castN K (m + 1)) (K.add (K.mul (pr K l) (eg K l)) (K.mul (pr K l) (eg K l))))
      (K.mul (castN K m) (K.mul (ef K l) (ef K l))) := by
  have h := newton_k1 K O m (uu K l) (by rw [len_uu]; exact hl)
  rw [s1_uu, e2_uu] at h
  exact h

end LibNewtonLast

#print axioms LibNewtonLast.s1_uu
#print axioms LibNewtonLast.e2_uu
#print axioms LibNewtonLast.newton_last

#print axioms LibNewtonLast.len_smul
#print axioms LibNewtonLast.len_uu
#print axioms LibNewtonLast.s1_smul
#print axioms LibNewtonLast.e2_smul
