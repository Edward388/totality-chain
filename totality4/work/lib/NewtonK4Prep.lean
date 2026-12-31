/-
  lib/NewtonK4Prep.lean — T46 shared library (G1041a): preparation for Newton's fourth inequality.

  Lists in a commutative ring:
    e5, e5_id        120 e₅ = s⁵ − 10s³p₂ + 15sp₂² + 20s²p₃ − 20p₂p₃ − 30sp₄ + 24p₅
    S1 T E c         Σ_z (z (E − zT + z²))²                    S1_id: = E²p₂ − 2ETp₃ + (T² + 2E)p₄ − 2Tp₅ + p₆
    S2 T c           Σ_{a<b} (x_a x_b (T − x_a − x_b))²         S2_id: 2·S2 = T²p₂² − 4Tp₂p₃ + 2p₂p₄ + 2p₃² − T²p₄ + 4Tp₅ − 4p₆
    S3 c             Σ_{a<b<c} (x_a x_b x_c)²                   S3_id: 6·S3 = p₂³ − 3p₂p₄ + 2p₆
  (with T = e₁(o), E = e₂(o): S1 = Σ_a (x_a e₂(o∖a))², S2 = Σ_{a<b} (x_a x_b e₁(o∖{a,b}))².)
  Ordered commutative ring: S1, S2, S3 ≥ 0. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK3Pos

namespace LibNewtonK4Prep
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibNewtonK3Pos

variable {R : Type} (K : CRing R)

def e5 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (e4 K l)) (e5 l)

theorem e5_id : ∀ l : List R, K.mul (castN K 120) (e5 K l)
    = K.add (K.add (K.add (K.add (K.add (K.add
        (K.mul (K.mul (s1 K l) (s1 K l)) (K.mul (s1 K l) (K.mul (s1 K l) (s1 K l))))
        (K.neg (K.mul (castN K 10) (K.mul (K.mul (s1 K l) (K.mul (s1 K l) (s1 K l))) (p2 K l)))))
        (K.mul (castN K 15) (K.mul (s1 K l) (K.mul (p2 K l) (p2 K l)))))
        (K.mul (castN K 20) (K.mul (K.mul (s1 K l) (s1 K l)) (p3 K l))))
        (K.neg (K.mul (castN K 20) (K.mul (p2 K l) (p3 K l)))))
        (K.neg (K.mul (castN K 30) (K.mul (s1 K l) (p4 K l)))))
      (K.mul (castN K 24) (p5 K l))
  | [] => by
    show K.mul (castN K 120) K.zero = K.add (K.add (K.add (K.add (K.add (K.add
        (K.mul (K.mul K.zero K.zero) (K.mul K.zero (K.mul K.zero K.zero)))
        (K.neg (K.mul (castN K 10) (K.mul (K.mul K.zero (K.mul K.zero K.zero)) K.zero))))
        (K.mul (castN K 15) (K.mul K.zero (K.mul K.zero K.zero))))
        (K.mul (castN K 20) (K.mul (K.mul K.zero K.zero) K.zero)))
        (K.neg (K.mul (castN K 20) (K.mul K.zero K.zero))))
        (K.neg (K.mul (castN K 30) (K.mul K.zero K.zero))))
      (K.mul (castN K 24) K.zero)
    lib_ring
  | x :: l => by
    show K.mul (castN K 120) (K.add (K.mul x (e4 K l)) (e5 K l))
      = K.add (K.add (K.add (K.add (K.add (K.add
        (K.mul (K.mul (K.add x (s1 K l)) (K.add x (s1 K l))) (K.mul (K.add x (s1 K l)) (K.mul (K.add x (s1 K l)) (K.add x (s1 K l)))))
        (K.neg (K.mul (castN K 10) (K.mul (K.mul (K.add x (s1 K l)) (K.mul (K.add x (s1 K l)) (K.add x (s1 K l)))) (K.add (K.mul x x) (p2 K l))))))
        (K.mul (castN K 15) (K.mul (K.add x (s1 K l)) (K.mul (K.add (K.mul x x) (p2 K l)) (K.add (K.mul x x) (p2 K l))))))
        (K.mul (castN K 20) (K.mul (K.mul (K.add x (s1 K l)) (K.add x (s1 K l))) (K.add (K.mul x (K.mul x x)) (p3 K l)))))
        (K.neg (K.mul (castN K 20) (K.mul (K.add (K.mul x x) (p2 K l)) (K.add (K.mul x (K.mul x x)) (p3 K l))))))
        (K.neg (K.mul (castN K 30) (K.mul (K.add x (s1 K l)) (K.add (K.mul (q2 K x) (q2 K x)) (p4 K l))))))
      (K.mul (castN K 24) (K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (p5 K l)))
    have ih := e5_id l
    have h4 := e4_id K l
    unfold q2
    lib_lcz K [ih, h4] [K.one, K.mul (castN K 5) x]

def S1 (T E : R) : List R → R
  | [] => K.zero
  | z :: c => K.add (K.mul (K.mul z (K.add (sub K E (K.mul z T)) (K.mul z z))) (K.mul z (K.add (sub K E (K.mul z T)) (K.mul z z)))) (S1 T E c)

theorem S1_id (T E : R) : ∀ c : List R, S1 K T E c
    = K.add (K.add (K.add (K.add (K.mul (K.mul E E) (p2 K c)) (K.neg (K.mul (castN K 2) (K.mul (K.mul E T) (p3 K c)))))
        (K.mul (K.add (K.mul T T) (K.mul (castN K 2) E)) (p4 K c))) (K.neg (K.mul (castN K 2) (K.mul T (p5 K c))))) (p6 K c)
  | [] => by
    show K.zero = K.add (K.add (K.add (K.add (K.mul (K.mul E E) K.zero) (K.neg (K.mul (castN K 2) (K.mul (K.mul E T) K.zero))))
        (K.mul (K.add (K.mul T T) (K.mul (castN K 2) E)) K.zero)) (K.neg (K.mul (castN K 2) (K.mul T K.zero)))) K.zero
    lib_ring
  | z :: c => by
    show K.add (K.mul (K.mul z (K.add (sub K E (K.mul z T)) (K.mul z z))) (K.mul z (K.add (sub K E (K.mul z T)) (K.mul z z)))) (S1 K T E c)
      = K.add (K.add (K.add (K.add (K.mul (K.mul E E) (K.add (K.mul z z) (p2 K c)))
          (K.neg (K.mul (castN K 2) (K.mul (K.mul E T) (K.add (K.mul z (K.mul z z)) (p3 K c))))))
          (K.mul (K.add (K.mul T T) (K.mul (castN K 2) E)) (K.add (K.mul (q2 K z) (q2 K z)) (p4 K c))))
          (K.neg (K.mul (castN K 2) (K.mul T (K.add (K.mul z (K.mul (q2 K z) (q2 K z))) (p5 K c))))))
        (K.add (K.mul (q2 K z) (K.mul (q2 K z) (q2 K z))) (p6 K c))
    rw [S1_id T E c]; unfold q2; lib_ringz

/-- Σ_{b∈c} (z x_b (T − z − x_b))². -/
def I2 (T z : R) : List R → R
  | [] => K.zero
  | b :: c => K.add (K.mul (K.mul (K.mul z b) (sub K (sub K T z) b)) (K.mul (K.mul z b) (sub K (sub K T z) b))) (I2 T z c)

theorem I2_id (T z : R) : ∀ c : List R, I2 K T z c
    = K.mul (K.mul z z) (K.add (K.add (K.mul (K.mul (sub K T z) (sub K T z)) (p2 K c))
        (K.neg (K.mul (castN K 2) (K.mul (sub K T z) (p3 K c))))) (p4 K c))
  | [] => by
    show K.zero = K.mul (K.mul z z) (K.add (K.add (K.mul (K.mul (sub K T z) (sub K T z)) K.zero)
        (K.neg (K.mul (castN K 2) (K.mul (sub K T z) K.zero)))) K.zero)
    lib_ring
  | b :: c => by
    show K.add (K.mul (K.mul (K.mul z b) (sub K (sub K T z) b)) (K.mul (K.mul z b) (sub K (sub K T z) b))) (I2 K T z c)
      = K.mul (K.mul z z) (K.add (K.add (K.mul (K.mul (sub K T z) (sub K T z)) (K.add (K.mul b b) (p2 K c)))
        (K.neg (K.mul (castN K 2) (K.mul (sub K T z) (K.add (K.mul b (K.mul b b)) (p3 K c))))))
        (K.add (K.mul (q2 K b) (q2 K b)) (p4 K c)))
    rw [I2_id T z c]; unfold q2; lib_ringz

def S2 (T : R) : List R → R
  | [] => K.zero
  | z :: c => K.add (I2 K T z c) (S2 T c)

theorem S2_id (T : R) : ∀ c : List R, K.mul (castN K 2) (S2 K T c)
    = K.add (K.add (K.add (K.add (K.add (K.add
        (K.mul (K.mul T T) (K.mul (p2 K c) (p2 K c)))
        (K.neg (K.mul (castN K 4) (K.mul T (K.mul (p2 K c) (p3 K c))))))
        (K.mul (castN K 2) (K.mul (p2 K c) (p4 K c))))
        (K.mul (castN K 2) (K.mul (p3 K c) (p3 K c))))
        (K.neg (K.mul (K.mul T T) (p4 K c))))
        (K.mul (castN K 4) (K.mul T (p5 K c))))
      (K.neg (K.mul (castN K 4) (p6 K c)))
  | [] => by
    show K.mul (castN K 2) K.zero = K.add (K.add (K.add (K.add (K.add (K.add
        (K.mul (K.mul T T) (K.mul K.zero K.zero)) (K.neg (K.mul (castN K 4) (K.mul T (K.mul K.zero K.zero)))))
        (K.mul (castN K 2) (K.mul K.zero K.zero))) (K.mul (castN K 2) (K.mul K.zero K.zero)))
        (K.neg (K.mul (K.mul T T) K.zero))) (K.mul (castN K 4) (K.mul T K.zero))) (K.neg (K.mul (castN K 4) K.zero))
    lib_ring
  | z :: c => by
    show K.mul (castN K 2) (K.add (I2 K T z c) (S2 K T c))
      = K.add (K.add (K.add (K.add (K.add (K.add
        (K.mul (K.mul T T) (K.mul (K.add (K.mul z z) (p2 K c)) (K.add (K.mul z z) (p2 K c))))
        (K.neg (K.mul (castN K 4) (K.mul T (K.mul (K.add (K.mul z z) (p2 K c)) (K.add (K.mul z (K.mul z z)) (p3 K c)))))))
        (K.mul (castN K 2) (K.mul (K.add (K.mul z z) (p2 K c)) (K.add (K.mul (q2 K z) (q2 K z)) (p4 K c)))))
        (K.mul (castN K 2) (K.mul (K.add (K.mul z (K.mul z z)) (p3 K c)) (K.add (K.mul z (K.mul z z)) (p3 K c)))))
        (K.neg (K.mul (K.mul T T) (K.add (K.mul (q2 K z) (q2 K z)) (p4 K c)))))
        (K.mul (castN K 4) (K.mul T (K.add (K.mul z (K.mul (q2 K z) (q2 K z))) (p5 K c)))))
      (K.neg (K.mul (castN K 4) (K.add (K.mul (q2 K z) (K.mul (q2 K z) (q2 K z))) (p6 K c))))
    have ih := S2_id T c
    rw [I2_id]; unfold q2
    lib_lcz K [ih] [K.one]

def S3 : List R → R
  | [] => K.zero
  | z :: c => K.add (K.mul (K.mul z z) (qq K c)) (S3 c)

theorem S3_id : ∀ c : List R, K.mul (castN K 6) (S3 K c)
    = K.add (K.add (K.mul (p2 K c) (K.mul (p2 K c) (p2 K c))) (K.neg (K.mul (castN K 3) (K.mul (p2 K c) (p4 K c)))))
        (K.mul (castN K 2) (p6 K c))
  | [] => by
    show K.mul (castN K 6) K.zero = K.add (K.add (K.mul K.zero (K.mul K.zero K.zero)) (K.neg (K.mul (castN K 3) (K.mul K.zero K.zero))))
        (K.mul (castN K 2) K.zero)
    lib_ring
  | z :: c => by
    show K.mul (castN K 6) (K.add (K.mul (K.mul z z) (qq K c)) (S3 K c))
      = K.add (K.add (K.mul (K.add (K.mul z z) (p2 K c)) (K.mul (K.add (K.mul z z) (p2 K c)) (K.add (K.mul z z) (p2 K c))))
          (K.neg (K.mul (castN K 3) (K.mul (K.add (K.mul z z) (p2 K c)) (K.add (K.mul (q2 K z) (q2 K z)) (p4 K c))))))
        (K.mul (castN K 2) (K.add (K.mul (q2 K z) (K.mul (q2 K z) (q2 K z))) (p6 K c)))
    have ih := S3_id c
    have hq := qq_id K c
    unfold q2
    lib_lcz K [ih, hq] [K.one, K.mul (castN K 3) (K.mul z z)]

variable (O : ORing K)

theorem S1_nonneg (T E : R) : ∀ c : List R, O.le K.zero (S1 K T E c)
  | [] => O.le_refl _
  | _ :: c => nn_add K O (sq_nn K O _) (S1_nonneg T E c)

theorem I2_nonneg (T z : R) : ∀ c : List R, O.le K.zero (I2 K T z c)
  | [] => O.le_refl _
  | _ :: c => nn_add K O (sq_nn K O _) (I2_nonneg T z c)

theorem S2_nonneg (T : R) : ∀ c : List R, O.le K.zero (S2 K T c)
  | [] => O.le_refl _
  | z :: c => nn_add K O (I2_nonneg K O T z c) (S2_nonneg T c)

theorem S3_nonneg : ∀ c : List R, O.le K.zero (S3 K c)
  | [] => O.le_refl _
  | z :: c => nn_add K O (O.mul_nonneg _ _ (sq_nn K O z) (qq_nonneg K O c)) (S3_nonneg c)

end LibNewtonK4Prep

#print axioms LibNewtonK4Prep.e5_id
#print axioms LibNewtonK4Prep.S1_id
#print axioms LibNewtonK4Prep.S2_id
#print axioms LibNewtonK4Prep.S3_id
#print axioms LibNewtonK4Prep.S3_nonneg

#print axioms LibNewtonK4Prep.I2_id
#print axioms LibNewtonK4Prep.S1_nonneg
#print axioms LibNewtonK4Prep.I2_nonneg
#print axioms LibNewtonK4Prep.S2_nonneg
