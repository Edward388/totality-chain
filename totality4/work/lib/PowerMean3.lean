/-
  lib/PowerMean3.lean — T46 shared library (G1057): power-mean inequalities of degree three for nonnegative lists.

    d3 l              Σ_{i<j} (x_i − x_j)² (x_i + x_j)
    d3_id             n p₃ − s₁ p₂ = d3                     (commutative ring, n = |l|)
    cheb3             all x ≥ 0 ⇒ s₁ p₂ ≤ n p₃              (Chebyshev)
    pm3               all x ≥ 0 ⇒ s₁³ ≤ n² p₃              (with QmAm: s₁² ≤ n p₂)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK2
import lib.QmAm

namespace LibPowerMean3
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R)

def i3 (x : R) : List R → R
  | [] => K.zero
  | y :: l => K.add (K.mul (K.mul (sub K x y) (sub K x y)) (K.add x y)) (i3 x l)

def d3 : List R → R
  | [] => K.zero
  | x :: l => K.add (i3 K x l) (d3 l)

theorem i3_eq (x : R) : ∀ l : List R, i3 K x l
    = K.add (K.add (K.add (K.mul (castN K l.length) (K.mul x (K.mul x x))) (K.neg (K.mul (K.mul x x) (s1 K l))))
        (K.neg (K.mul x (p2 K l)))) (p3 K l)
  | [] => by
    show K.zero = K.add (K.add (K.add (K.mul K.zero (K.mul x (K.mul x x))) (K.neg (K.mul (K.mul x x) K.zero))) (K.neg (K.mul x K.zero))) K.zero
    lib_ring
  | y :: l => by
    show K.add (K.mul (K.mul (sub K x y) (sub K x y)) (K.add x y)) (i3 K x l)
      = K.add (K.add (K.add (K.mul (K.add K.one (castN K l.length)) (K.mul x (K.mul x x))) (K.neg (K.mul (K.mul x x) (K.add y (s1 K l)))))
        (K.neg (K.mul x (K.add (K.mul y y) (p2 K l))))) (K.add (K.mul y (K.mul y y)) (p3 K l))
    rw [i3_eq x l]; lib_ring

theorem d3_id : ∀ l : List R,
    K.add (K.mul (castN K l.length) (p3 K l)) (K.neg (K.mul (s1 K l) (p2 K l))) = d3 K l
  | [] => by show K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero)) = K.zero; lib_ring
  | x :: l => by
    show K.add (K.mul (K.add K.one (castN K l.length)) (K.add (K.mul x (K.mul x x)) (p3 K l)))
        (K.neg (K.mul (K.add x (s1 K l)) (K.add (K.mul x x) (p2 K l))))
      = K.add (i3 K x l) (d3 K l)
    rw [← d3_id l, i3_eq]; lib_ring

variable (O : ORing K)

theorem i3_nonneg (x : R) (hx : O.le K.zero x) : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (i3 K x l)
  | [], _ => O.le_refl _
  | y :: l, h => nn_add K O (O.mul_nonneg _ _ (sq_nn K O _) (nn_add K O hx (h y (List.Mem.head _))))
      (i3_nonneg x hx l (fun z hz => h z (List.Mem.tail _ hz)))

theorem d3_nonneg : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (d3 K l)
  | [], _ => O.le_refl _
  | x :: l, h => nn_add K O (i3_nonneg K O x (h x (List.Mem.head _)) l (fun z hz => h z (List.Mem.tail _ hz)))
      (d3_nonneg l (fun z hz => h z (List.Mem.tail _ hz)))

/-- **Chebyshev**: s₁ p₂ ≤ n p₃ for nonnegative entries. -/
theorem cheb3 (l : List R) (h : ∀ y, y ∈ l → O.le K.zero y) :
    O.le (K.mul (s1 K l) (p2 K l)) (K.mul (castN K l.length) (p3 K l)) := by
  have hd := d3_nonneg K O l h
  rw [← d3_id] at hd
  exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ hd (O.le_refl (K.mul (s1 K l) (p2 K l))))

theorem s1_nonneg : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (s1 K l)
  | [], _ => O.le_refl _
  | x :: l, h => nn_add K O (h x (List.Mem.head _)) (s1_nonneg l (fun z hz => h z (List.Mem.tail _ hz)))

/-- **Power mean, degree three**: s₁³ ≤ n² p₃ for nonnegative entries. -/
theorem pm3 (l : List R) (h : ∀ y, y ∈ l → O.le K.zero y) :
    O.le (K.mul (s1 K l) (K.mul (s1 K l) (s1 K l)))
      (K.mul (K.mul (castN K l.length) (castN K l.length)) (p3 K l)) := by
  have hs := s1_nonneg K O l h
  have q := LibQmAm.qm_am K O l
  have a := O.mul_le_mul_right _ _ _ q hs
  have c := O.mul_le_mul_right _ _ _ (cheb3 K O l h) (castN_nonneg K O l.length)
  have a' : O.le (K.mul (s1 K l) (K.mul (s1 K l) (s1 K l))) (K.mul (castN K l.length) (K.mul (s1 K l) (p2 K l))) :=
    congr_le K O (by lib_ring) (by lib_ring) a
  have c' : O.le (K.mul (castN K l.length) (K.mul (s1 K l) (p2 K l))) (K.mul (K.mul (castN K l.length) (castN K l.length)) (p3 K l)) :=
    congr_le K O (by lib_ring) (by lib_ring) c
  exact O.le_trans _ _ _ a' c'

end LibPowerMean3

#print axioms LibPowerMean3.d3_id
#print axioms LibPowerMean3.cheb3
#print axioms LibPowerMean3.pm3

#print axioms LibPowerMean3.i3_eq
#print axioms LibPowerMean3.i3_nonneg
#print axioms LibPowerMean3.d3_nonneg
#print axioms LibPowerMean3.s1_nonneg
