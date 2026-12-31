/-
  lib/PowerMean23.lean — T46 shared library (G1061): comparing the quadratic and cubic means of nonnegative lists.

    e23_id    s₁ p₃ − p₂² = Σ_{i<j} x_i x_j (x_i − x_j)²       (commutative ring)
    cs23      all x ≥ 0 ⇒ p₂² ≤ s₁ p₃
    pm23      all x ≥ 0 ⇒ p₂³ ≤ n p₃²                           ((p₂/n)^{1/2} ≤ (p₃/n)^{1/3})
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PowerMean3

namespace LibPowerMean23
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibPowerMean3 LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R)

def j3 (x : R) : List R → R
  | [] => K.zero
  | y :: l => K.add (K.mul (K.mul x y) (K.mul (sub K x y) (sub K x y))) (j3 x l)

def g3 : List R → R
  | [] => K.zero
  | x :: l => K.add (j3 K x l) (g3 l)

theorem j3_eq (x : R) : ∀ l : List R, j3 K x l
    = K.add (K.add (K.mul (K.mul x (K.mul x x)) (s1 K l)) (K.neg (K.mul (K.mul (castN K 2) (K.mul x x)) (p2 K l)))) (K.mul x (p3 K l))
  | [] => by
    show K.zero = K.add (K.add (K.mul (K.mul x (K.mul x x)) K.zero) (K.neg (K.mul (K.mul (castN K 2) (K.mul x x)) K.zero))) (K.mul x K.zero)
    lib_ring
  | y :: l => by
    show K.add (K.mul (K.mul x y) (K.mul (sub K x y) (sub K x y))) (j3 K x l)
      = K.add (K.add (K.mul (K.mul x (K.mul x x)) (K.add y (s1 K l))) (K.neg (K.mul (K.mul (castN K 2) (K.mul x x)) (K.add (K.mul y y) (p2 K l)))))
          (K.mul x (K.add (K.mul y (K.mul y y)) (p3 K l)))
    rw [j3_eq x l]; lib_ring

theorem e23_id : ∀ l : List R, K.add (K.mul (s1 K l) (p3 K l)) (K.neg (K.mul (p2 K l) (p2 K l))) = g3 K l
  | [] => by show K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero)) = K.zero; lib_ring
  | x :: l => by
    show K.add (K.mul (K.add x (s1 K l)) (K.add (K.mul x (K.mul x x)) (p3 K l)))
        (K.neg (K.mul (K.add (K.mul x x) (p2 K l)) (K.add (K.mul x x) (p2 K l))))
      = K.add (j3 K x l) (g3 K l)
    rw [← e23_id l, j3_eq]; lib_ring

variable (O : ORing K)

theorem j3_nonneg (x : R) (hx : O.le K.zero x) : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (j3 K x l)
  | [], _ => O.le_refl _
  | y :: l, h => nn_add K O (O.mul_nonneg _ _ (O.mul_nonneg _ _ hx (h y (List.Mem.head _))) (sq_nn K O _))
      (j3_nonneg x hx l (fun z hz => h z (List.Mem.tail _ hz)))

theorem g3_nonneg : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (g3 K l)
  | [], _ => O.le_refl _
  | x :: l, h => nn_add K O (j3_nonneg K O x (h x (List.Mem.head _)) l (fun z hz => h z (List.Mem.tail _ hz)))
      (g3_nonneg l (fun z hz => h z (List.Mem.tail _ hz)))

theorem cs23 (l : List R) (h : ∀ y, y ∈ l → O.le K.zero y) : O.le (K.mul (p2 K l) (p2 K l)) (K.mul (s1 K l) (p3 K l)) := by
  have hg := g3_nonneg K O l h
  rw [← e23_id] at hg
  exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ hg (O.le_refl (K.mul (p2 K l) (p2 K l))))

theorem p2_nonneg' : ∀ l : List R, O.le K.zero (p2 K l)
  | [] => O.le_refl _
  | x :: l => nn_add K O (sq_nn K O x) (p2_nonneg' l)

theorem p3_nonneg : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (p3 K l)
  | [], _ => O.le_refl _
  | x :: l, h =>
    have hx := h x (List.Mem.head _)
    nn_add K O (O.mul_nonneg _ _ hx (O.mul_nonneg _ _ hx hx)) (p3_nonneg l (fun z hz => h z (List.Mem.tail _ hz)))

/-- **p₂³ ≤ n p₃²** for nonnegative entries. -/
theorem pm23 (l : List R) (h : ∀ y, y ∈ l → O.le K.zero y) :
    O.le (K.mul (p2 K l) (K.mul (p2 K l) (p2 K l))) (K.mul (castN K l.length) (K.mul (p3 K l) (p3 K l))) := by
  have a := O.mul_le_mul_right _ _ _ (cs23 K O l h) (p2_nonneg' K O l)
  have c := O.mul_le_mul_right _ _ _ (cheb3 K O l h) (p3_nonneg K O l h)
  have a' : O.le (K.mul (p2 K l) (K.mul (p2 K l) (p2 K l))) (K.mul (K.mul (s1 K l) (p2 K l)) (p3 K l)) :=
    congr_le K O (by lib_ring) (by lib_ring) a
  have c' : O.le (K.mul (K.mul (s1 K l) (p2 K l)) (p3 K l)) (K.mul (castN K l.length) (K.mul (p3 K l) (p3 K l))) :=
    congr_le K O rfl (by lib_ring) c
  exact O.le_trans _ _ _ a' c'

end LibPowerMean23

#print axioms LibPowerMean23.e23_id
#print axioms LibPowerMean23.cs23
#print axioms LibPowerMean23.pm23

#print axioms LibPowerMean23.j3_eq
#print axioms LibPowerMean23.j3_nonneg
#print axioms LibPowerMean23.g3_nonneg
#print axioms LibPowerMean23.p2_nonneg'
#print axioms LibPowerMean23.p3_nonneg
