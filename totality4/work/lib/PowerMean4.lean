/-
  lib/PowerMean4.lean — T46 shared library (G1058): power-mean inequality of degree four for nonnegative lists.

    d4_id     n p₄ − s₁ p₃ = Σ_{i<j} (x_i − x_j)² (x_i² + x_i x_j + x_j²)
    cheb4     all x ≥ 0 ⇒ s₁ p₃ ≤ n p₄
    pm4       all x ≥ 0 ⇒ s₁⁴ ≤ n³ p₄                     (with PowerMean3.pm3)
    sq_pm     p₂² ≤ n p₄  (any entries; QmAm for the list of squares)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PowerMean3
import lib.NewtonK3Prep

namespace LibPowerMean4
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibPowerMean3 LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R)

def i4 (x : R) : List R → R
  | [] => K.zero
  | y :: l => K.add (K.mul (K.mul (sub K x y) (sub K x y)) (K.add (K.add (K.mul x x) (K.mul x y)) (K.mul y y))) (i4 x l)

def d4 : List R → R
  | [] => K.zero
  | x :: l => K.add (i4 K x l) (d4 l)

theorem i4_eq (x : R) : ∀ l : List R, i4 K x l
    = K.add (K.add (K.add (K.mul (castN K l.length) (K.mul (K.mul x x) (K.mul x x))) (K.neg (K.mul (K.mul x (K.mul x x)) (s1 K l))))
        (K.neg (K.mul x (p3 K l)))) (p4 K l)
  | [] => by
    show K.zero = K.add (K.add (K.add (K.mul K.zero (K.mul (K.mul x x) (K.mul x x))) (K.neg (K.mul (K.mul x (K.mul x x)) K.zero))) (K.neg (K.mul x K.zero))) K.zero
    lib_ring
  | y :: l => by
    show K.add (K.mul (K.mul (sub K x y) (sub K x y)) (K.add (K.add (K.mul x x) (K.mul x y)) (K.mul y y))) (i4 K x l)
      = K.add (K.add (K.add (K.mul (K.add K.one (castN K l.length)) (K.mul (K.mul x x) (K.mul x x))) (K.neg (K.mul (K.mul x (K.mul x x)) (K.add y (s1 K l)))))
        (K.neg (K.mul x (K.add (K.mul y (K.mul y y)) (p3 K l))))) (K.add (K.mul (q2 K y) (q2 K y)) (p4 K l))
    rw [i4_eq x l]; unfold q2; lib_ring

theorem d4_id : ∀ l : List R,
    K.add (K.mul (castN K l.length) (p4 K l)) (K.neg (K.mul (s1 K l) (p3 K l))) = d4 K l
  | [] => by show K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero)) = K.zero; lib_ring
  | x :: l => by
    show K.add (K.mul (K.add K.one (castN K l.length)) (K.add (K.mul (q2 K x) (q2 K x)) (p4 K l)))
        (K.neg (K.mul (K.add x (s1 K l)) (K.add (K.mul x (K.mul x x)) (p3 K l))))
      = K.add (i4 K x l) (d4 K l)
    rw [← d4_id l, i4_eq]; unfold q2; lib_ring

variable (O : ORing K)

theorem i4_nonneg (x : R) (hx : O.le K.zero x) : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (i4 K x l)
  | [], _ => O.le_refl _
  | y :: l, h =>
    have hy := h y (List.Mem.head _)
    nn_add K O (O.mul_nonneg _ _ (sq_nn K O _) (nn_add K O (nn_add K O (sq_nn K O x) (O.mul_nonneg _ _ hx hy)) (sq_nn K O y)))
      (i4_nonneg x hx l (fun z hz => h z (List.Mem.tail _ hz)))

theorem d4_nonneg : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (d4 K l)
  | [], _ => O.le_refl _
  | x :: l, h => nn_add K O (i4_nonneg K O x (h x (List.Mem.head _)) l (fun z hz => h z (List.Mem.tail _ hz)))
      (d4_nonneg l (fun z hz => h z (List.Mem.tail _ hz)))

/-- **Chebyshev, degree four**: s₁ p₃ ≤ n p₄ for nonnegative entries. -/
theorem cheb4 (l : List R) (h : ∀ y, y ∈ l → O.le K.zero y) :
    O.le (K.mul (s1 K l) (p3 K l)) (K.mul (castN K l.length) (p4 K l)) := by
  have hd := d4_nonneg K O l h
  rw [← d4_id] at hd
  exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ hd (O.le_refl (K.mul (s1 K l) (p3 K l))))

/-- **Power mean, degree four**: s₁⁴ ≤ n³ p₄ for nonnegative entries. -/
theorem pm4 (l : List R) (h : ∀ y, y ∈ l → O.le K.zero y) :
    O.le (K.mul (s1 K l) (K.mul (s1 K l) (K.mul (s1 K l) (s1 K l))))
      (K.mul (K.mul (castN K l.length) (K.mul (castN K l.length) (castN K l.length))) (p4 K l)) := by
  have hs := s1_nonneg K O l h
  have a := O.mul_le_mul_right _ _ _ (pm3 K O l h) hs
  have c := O.mul_le_mul_right _ _ _ (cheb4 K O l h) (O.mul_nonneg _ _ (castN_nonneg K O l.length) (castN_nonneg K O l.length))
  have a' : O.le (K.mul (s1 K l) (K.mul (s1 K l) (K.mul (s1 K l) (s1 K l))))
      (K.mul (K.mul (castN K l.length) (castN K l.length)) (K.mul (s1 K l) (p3 K l))) := congr_le K O (by lib_ring) (by lib_ring) a
  have c' : O.le (K.mul (K.mul (castN K l.length) (castN K l.length)) (K.mul (s1 K l) (p3 K l)))
      (K.mul (K.mul (castN K l.length) (K.mul (castN K l.length) (castN K l.length))) (p4 K l)) := congr_le K O (by lib_ring) (by lib_ring) c
  exact O.le_trans _ _ _ a' c'

def sql : List R → List R
  | [] => []
  | x :: l => K.mul x x :: sql l

theorem sql_len : ∀ l : List R, (sql K l).length = l.length
  | [] => rfl
  | _ :: l => by show (sql K l).length + 1 = l.length + 1; rw [sql_len l]

theorem s1_sql : ∀ l : List R, s1 K (sql K l) = p2 K l
  | [] => rfl
  | x :: l => by show K.add (K.mul x x) (s1 K (sql K l)) = K.add (K.mul x x) (p2 K l); rw [s1_sql l]

theorem p2_sql : ∀ l : List R, p2 K (sql K l) = p4 K l
  | [] => rfl
  | x :: l => by show K.add (K.mul (K.mul x x) (K.mul x x)) (p2 K (sql K l)) = K.add (K.mul (q2 K x) (q2 K x)) (p4 K l); rw [p2_sql l]; rfl

/-- **p₂² ≤ n p₄** for any entries. -/
theorem sq_pm (l : List R) : O.le (K.mul (p2 K l) (p2 K l)) (K.mul (castN K l.length) (p4 K l)) := by
  have h := LibQmAm.qm_am K O (sql K l)
  rw [s1_sql, p2_sql, sql_len] at h
  exact h

end LibPowerMean4

#print axioms LibPowerMean4.d4_id
#print axioms LibPowerMean4.cheb4
#print axioms LibPowerMean4.pm4
#print axioms LibPowerMean4.sq_pm

#print axioms LibPowerMean4.i4_eq
#print axioms LibPowerMean4.i4_nonneg
#print axioms LibPowerMean4.d4_nonneg
#print axioms LibPowerMean4.sql_len
#print axioms LibPowerMean4.s1_sql
#print axioms LibPowerMean4.p2_sql
