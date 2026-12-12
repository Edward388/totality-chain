/-
  lib/NewtonK3Prep.lean — T46 shared library (G1039a): preparation for Newton's third inequality.

  Lists in a commutative ring (s1, p2, e2 from LibNewtonK1; p3, e3, e3_id from LibNewtonK2):
    p4, p5, p6, e4       Σ x⁴, Σ x⁵, Σ x⁶, e₄
    e4_id                24 e₄ = s₁⁴ − 6 s₁² p₂ + 3 p₂² + 8 s₁ p₃ − 6 p₄
    Front y l r          |r| + 1 = |l| and s1, p2, …, p6 of l are those of y :: r
    mem_front            y ∈ l ⇒ ∃ r, Front y l r                 (no decidable equality needed)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK2

namespace LibNewtonK3Prep
open DetChain LibRing LibNewtonK1 LibNewtonK2

variable {R : Type} (K : CRing R)

def q2 (x : R) : R := K.mul x x
def p4 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul (q2 K x) (q2 K x)) (p4 l)
def p5 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (p5 l)
def p6 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x))) (p6 l)
def e4 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (e3 K l)) (e4 l)

theorem e4_id : ∀ l : List R, K.mul (castN K 24) (e4 K l)
    = K.add (K.add (K.add (K.add (K.mul (K.mul (s1 K l) (s1 K l)) (K.mul (s1 K l) (s1 K l)))
        (K.neg (K.mul (castN K 6) (K.mul (K.mul (s1 K l) (s1 K l)) (p2 K l)))))
        (K.mul (castN K 3) (K.mul (p2 K l) (p2 K l))))
        (K.mul (castN K 8) (K.mul (s1 K l) (p3 K l))))
      (K.neg (K.mul (castN K 6) (p4 K l)))
  | [] => by
    show K.mul (castN K 24) K.zero = K.add (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero))
        (K.neg (K.mul (castN K 6) (K.mul (K.mul K.zero K.zero) K.zero))))
        (K.mul (castN K 3) (K.mul K.zero K.zero))) (K.mul (castN K 8) (K.mul K.zero K.zero))) (K.neg (K.mul (castN K 6) K.zero))
    lib_ring
  | x :: l => by
    show K.mul (castN K 24) (K.add (K.mul x (e3 K l)) (e4 K l))
      = K.add (K.add (K.add (K.add (K.mul (K.mul (K.add x (s1 K l)) (K.add x (s1 K l))) (K.mul (K.add x (s1 K l)) (K.add x (s1 K l))))
          (K.neg (K.mul (castN K 6) (K.mul (K.mul (K.add x (s1 K l)) (K.add x (s1 K l))) (K.add (K.mul x x) (p2 K l))))))
          (K.mul (castN K 3) (K.mul (K.add (K.mul x x) (p2 K l)) (K.add (K.mul x x) (p2 K l)))))
          (K.mul (castN K 8) (K.mul (K.add x (s1 K l)) (K.add (K.mul x (K.mul x x)) (p3 K l)))))
        (K.neg (K.mul (castN K 6) (K.add (K.mul (q2 K x) (q2 K x)) (p4 K l))))
    have ih := e4_id l
    have h3 := e3_id K l
    unfold q2
    lib_lcz K [ih, h3] [K.one, K.mul (castN K 4) x]

def Front (y : R) (l r : List R) : Prop :=
  r.length + 1 = l.length ∧ s1 K l = K.add y (s1 K r) ∧ p2 K l = K.add (K.mul y y) (p2 K r) ∧
  p3 K l = K.add (K.mul y (K.mul y y)) (p3 K r) ∧ p4 K l = K.add (K.mul (q2 K y) (q2 K y)) (p4 K r) ∧
  p5 K l = K.add (K.mul y (K.mul (q2 K y) (q2 K y))) (p5 K r) ∧ p6 K l = K.add (K.mul (q2 K y) (K.mul (q2 K y) (q2 K y))) (p6 K r)

theorem mem_front {y : R} : ∀ {l : List R}, y ∈ l → ∃ r : List R, Front K y l r
  | _ :: r, List.Mem.head _ => ⟨r, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | x :: l, List.Mem.tail _ h => by
    obtain ⟨r, h0, h1, h2, h3, h4, h5, h6⟩ := mem_front h
    refine ⟨x :: r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

end LibNewtonK3Prep

#print axioms LibNewtonK3Prep.e4_id
#print axioms LibNewtonK3Prep.mem_front
