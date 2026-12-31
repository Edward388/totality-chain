/-
  lib/NewtonK5Prep.lean — T46 shared library (G1048a): preparation for Newton's fifth inequality (part 1).

  Lists in a commutative ring:
    p7, p8, e6         Σ x⁷, Σ x⁸, e₆
    e6_id              720 e₆ = s⁶ − 15s⁴p₂ + 45s²p₂² − 15p₂³ + 40s³p₃ − 120sp₂p₃ + 40p₃² − 90s²p₄ + 90p₂p₄ + 144sp₅ − 120p₆
    Front8, mem_front8 y ∈ l ⇒ l and y :: r share s₁, p₂, …, p₈ (no decidable equality)
    E4sq c             Σ_{|A|=4} Π_{a∈A} x_a²        E4sq_id: 24·E4sq = p₂⁴ − 6p₂²p₄ + 3p₄² + 8p₂p₆ − 6p₈
    T1 T E2 E3 c       Σ_z (z (E3 − z E2 + z² T − z³))²   T1_id: closed form in p₂, …, p₈
  (with T = e₁(o), E2 = e₂(o), E3 = e₃(o): T1 = Σ_a (x_a e₃(o∖a))².)
  Ordered commutative ring: E4sq, T1 ≥ 0. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK4Prep

namespace LibNewtonK5Prep
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibNewtonK3Pos LibNewtonK4Prep

variable {R : Type} (K : CRing R)

def p7 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x)))) (p7 l)
def p8 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul (K.mul (q2 K x) (q2 K x)) (K.mul (q2 K x) (q2 K x))) (p8 l)
def e6 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (e5 K l)) (e6 l)

def E6P (s p2 p3 p4 p5 p6 : R) : R :=
  K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add
    (K.mul (K.mul s s) (K.mul (K.mul s s) (K.mul s s)))
    (K.neg (K.mul (castN K 15) (K.mul (K.mul (K.mul s s) (K.mul s s)) p2))))
    (K.mul (castN K 45) (K.mul (K.mul s s) (K.mul p2 p2))))
    (K.neg (K.mul (castN K 15) (K.mul p2 (K.mul p2 p2)))))
    (K.mul (castN K 40) (K.mul (K.mul s (K.mul s s)) p3)))
    (K.neg (K.mul (castN K 120) (K.mul s (K.mul p2 p3)))))
    (K.mul (castN K 40) (K.mul p3 p3)))
    (K.neg (K.mul (castN K 90) (K.mul (K.mul s s) p4))))
    (K.mul (castN K 90) (K.mul p2 p4)))
    (K.mul (castN K 144) (K.mul s p5)))
    (K.neg (K.mul (castN K 120) p6))

theorem e6_id : ∀ l : List R, K.mul (castN K 720) (e6 K l) = E6P K (s1 K l) (p2 K l) (p3 K l) (p4 K l) (p5 K l) (p6 K l)
  | [] => by show K.mul (castN K 720) K.zero = E6P K K.zero K.zero K.zero K.zero K.zero K.zero; unfold E6P; lib_ring
  | x :: l => by
    show K.mul (castN K 720) (K.add (K.mul x (e5 K l)) (e6 K l))
      = E6P K (K.add x (s1 K l)) (K.add (K.mul x x) (p2 K l)) (K.add (K.mul x (K.mul x x)) (p3 K l))
          (K.add (K.mul (q2 K x) (q2 K x)) (p4 K l)) (K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (p5 K l))
          (K.add (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x))) (p6 K l))
    have ih := e6_id l
    have h5 := e5_id K l
    unfold E6P at ih ⊢; unfold q2
    lib_lcz K [ih, h5] [K.one, K.mul (castN K 6) x]

def Front8 (y : R) (l r : List R) : Prop :=
  Front K y l r ∧ p7 K l = K.add (K.mul y (K.mul (q2 K y) (K.mul (q2 K y) (q2 K y)))) (p7 K r) ∧
    p8 K l = K.add (K.mul (K.mul (q2 K y) (q2 K y)) (K.mul (q2 K y) (q2 K y))) (p8 K r)

theorem mem_front8 {y : R} : ∀ {l : List R}, y ∈ l → ∃ r : List R, Front8 K y l r
  | _ :: r, List.Mem.head _ => ⟨r, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | x :: l, List.Mem.tail _ h => by
    obtain ⟨r, ⟨h0, h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := mem_front8 h
    refine ⟨x :: r, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · show r.length + 1 + 1 = l.length + 1; rw [h0]
    · show K.add x (s1 K l) = K.add y (K.add x (s1 K r)); rw [h1]; lib_ring
    · show K.add (K.mul x x) (p2 K l) = K.add (K.mul y y) (K.add (K.mul x x) (p2 K r)); rw [h2]; lib_ring
    · show K.add (K.mul x (K.mul x x)) (p3 K l) = K.add (K.mul y (K.mul y y)) (K.add (K.mul x (K.mul x x)) (p3 K r)); rw [h3]; lib_ring
    · show K.add (K.mul (q2 K x) (q2 K x)) (p4 K l) = K.add (K.mul (q2 K y) (q2 K y)) (K.add (K.mul (q2 K x) (q2 K x)) (p4 K r))
      rw [h4]; lib_ring
    · show K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (p5 K l)
        = K.add (K.mul y (K.mul (q2 K y) (q2 K y))) (K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (p5 K r))
      rw [h5]; lib_ring
    · show K.add (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x))) (p6 K l)
        = K.add (K.mul (q2 K y) (K.mul (q2 K y) (q2 K y))) (K.add (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x))) (p6 K r))
      rw [h6]; lib_ring
    · show K.add (K.mul x (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x)))) (p7 K l)
        = K.add (K.mul y (K.mul (q2 K y) (K.mul (q2 K y) (q2 K y)))) (K.add (K.mul x (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x)))) (p7 K r))
      rw [h7]; lib_ring
    · show K.add (K.mul (K.mul (q2 K x) (q2 K x)) (K.mul (q2 K x) (q2 K x))) (p8 K l)
        = K.add (K.mul (K.mul (q2 K y) (q2 K y)) (K.mul (q2 K y) (q2 K y))) (K.add (K.mul (K.mul (q2 K x) (q2 K x)) (K.mul (q2 K x) (q2 K x))) (p8 K r))
      rw [h8]; lib_ring

def E4sq : List R → R
  | [] => K.zero
  | z :: c => K.add (K.mul (K.mul z z) (S3 K c)) (E4sq c)

theorem E4sq_id : ∀ c : List R, K.mul (castN K 24) (E4sq K c)
    = K.add (K.add (K.add (K.add (K.mul (K.mul (p2 K c) (p2 K c)) (K.mul (p2 K c) (p2 K c)))
        (K.neg (K.mul (castN K 6) (K.mul (K.mul (p2 K c) (p2 K c)) (p4 K c)))))
        (K.mul (castN K 3) (K.mul (p4 K c) (p4 K c))))
        (K.mul (castN K 8) (K.mul (p2 K c) (p6 K c))))
      (K.neg (K.mul (castN K 6) (p8 K c)))
  | [] => by
    show K.mul (castN K 24) K.zero = K.add (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))
        (K.neg (K.mul (castN K 6) (K.mul (K.mul K.zero K.zero) K.zero)))) (K.mul (castN K 3) (K.mul K.zero K.zero)))
        (K.mul (castN K 8) (K.mul K.zero K.zero))) (K.neg (K.mul (castN K 6) K.zero))
    lib_ring
  | z :: c => by
    show K.mul (castN K 24) (K.add (K.mul (K.mul z z) (S3 K c)) (E4sq K c))
      = K.add (K.add (K.add (K.add (K.mul (K.mul (K.add (K.mul z z) (p2 K c)) (K.add (K.mul z z) (p2 K c))) (K.mul (K.add (K.mul z z) (p2 K c)) (K.add (K.mul z z) (p2 K c))))
        (K.neg (K.mul (castN K 6) (K.mul (K.mul (K.add (K.mul z z) (p2 K c)) (K.add (K.mul z z) (p2 K c))) (K.add (K.mul (q2 K z) (q2 K z)) (p4 K c))))))
        (K.mul (castN K 3) (K.mul (K.add (K.mul (q2 K z) (q2 K z)) (p4 K c)) (K.add (K.mul (q2 K z) (q2 K z)) (p4 K c)))))
        (K.mul (castN K 8) (K.mul (K.add (K.mul z z) (p2 K c)) (K.add (K.mul (q2 K z) (K.mul (q2 K z) (q2 K z))) (p6 K c)))))
      (K.neg (K.mul (castN K 6) (K.add (K.mul (K.mul (q2 K z) (q2 K z)) (K.mul (q2 K z) (q2 K z))) (p8 K c))))
    have ih := E4sq_id c
    have h3 := S3_id K c
    unfold q2
    lib_lcz K [ih, h3] [K.one, K.mul (castN K 4) (K.mul z z)]

def T1 (T E2 E3 : R) : List R → R
  | [] => K.zero
  | z :: c => K.add (K.mul (K.mul z (K.add (K.add (sub K E3 (K.mul z E2)) (K.mul (K.mul z z) T)) (K.neg (K.mul z (K.mul z z)))))
      (K.mul z (K.add (K.add (sub K E3 (K.mul z E2)) (K.mul (K.mul z z) T)) (K.neg (K.mul z (K.mul z z)))))) (T1 T E2 E3 c)

def T1P (T E2 E3 p2 p3 p4 p5 p6 p7 p8 : R) : R :=
  K.add (K.add (K.add (K.add (K.add (K.add
    (K.mul (K.mul E3 E3) p2)
    (K.neg (K.mul (castN K 2) (K.mul (K.mul E3 E2) p3))))
    (K.mul (K.add (K.mul E2 E2) (K.mul (castN K 2) (K.mul E3 T))) p4))
    (K.neg (K.mul (K.add (K.mul (castN K 2) E3) (K.mul (castN K 2) (K.mul E2 T))) p5)))
    (K.mul (K.add (K.mul T T) (K.mul (castN K 2) E2)) p6))
    (K.neg (K.mul (castN K 2) (K.mul T p7))))
    p8

theorem T1_id (T E2 E3 : R) : ∀ c : List R, T1 K T E2 E3 c
    = T1P K T E2 E3 (p2 K c) (p3 K c) (p4 K c) (p5 K c) (p6 K c) (p7 K c) (p8 K c)
  | [] => by show K.zero = T1P K T E2 E3 K.zero K.zero K.zero K.zero K.zero K.zero K.zero; unfold T1P; lib_ring
  | z :: c => by
    show K.add (K.mul (K.mul z (K.add (K.add (sub K E3 (K.mul z E2)) (K.mul (K.mul z z) T)) (K.neg (K.mul z (K.mul z z)))))
      (K.mul z (K.add (K.add (sub K E3 (K.mul z E2)) (K.mul (K.mul z z) T)) (K.neg (K.mul z (K.mul z z)))))) (T1 K T E2 E3 c)
      = T1P K T E2 E3 (K.add (K.mul z z) (p2 K c)) (K.add (K.mul z (K.mul z z)) (p3 K c)) (K.add (K.mul (q2 K z) (q2 K z)) (p4 K c))
          (K.add (K.mul z (K.mul (q2 K z) (q2 K z))) (p5 K c)) (K.add (K.mul (q2 K z) (K.mul (q2 K z) (q2 K z))) (p6 K c))
          (K.add (K.mul z (K.mul (q2 K z) (K.mul (q2 K z) (q2 K z)))) (p7 K c)) (K.add (K.mul (K.mul (q2 K z) (q2 K z)) (K.mul (q2 K z) (q2 K z))) (p8 K c))
    rw [T1_id T E2 E3 c]; unfold T1P q2; lib_ringz

variable (O : ORing K)

theorem E4sq_nonneg : ∀ c : List R, O.le K.zero (E4sq K c)
  | [] => O.le_refl _
  | z :: c => nn_add K O (O.mul_nonneg _ _ (sq_nn K O z) (S3_nonneg K O c)) (E4sq_nonneg c)

theorem T1_nonneg (T E2 E3 : R) : ∀ c : List R, O.le K.zero (T1 K T E2 E3 c)
  | [] => O.le_refl _
  | _ :: c => nn_add K O (sq_nn K O _) (T1_nonneg T E2 E3 c)

end LibNewtonK5Prep

#print axioms LibNewtonK5Prep.e6_id
#print axioms LibNewtonK5Prep.mem_front8
#print axioms LibNewtonK5Prep.E4sq_id
#print axioms LibNewtonK5Prep.T1_id
#print axioms LibNewtonK5Prep.T1_nonneg

#print axioms LibNewtonK5Prep.E4sq_nonneg
