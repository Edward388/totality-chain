/-
  lib/NewtonK4Pos.lean — T46 shared library (G1041c): nonnegativity of the pair sum for Newton's fourth inequality.

  Ordered commutative ring (YMChain.ORing):
    p5_cat, p6_cat    power sums of the own concatenation cat
    h4_nonneg_of      P_k = x^k + y^k + p_k(c) (k = 1..6) ⇒
                      h4 P x y = (x−y)² ((6e₃(c))² + 12 S1 + 12 S2 + 36 S3) ≥ 0   (T = s₁(c), E = e₂(c))
    pairs_nonneg      P_k = p_k(pre) + p_k(l) ⇒ 0 ≤ Σ_{i<j} h4 P x_i x_j
    pairs_self_nonneg P = power sums of l ⇒ 0 ≤ Σ_{i<j} h4 P x_i x_j
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK4Sum

namespace LibNewtonK4Pos
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibNewtonK3Pos LibNewtonK4Prep LibNewtonK4Sum LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R)

theorem p5_cat (r : List R) : ∀ a : List R, p5 K (cat a r) = K.add (p5 K a) (p5 K r)
  | [] => by show p5 K r = K.add K.zero (p5 K r); lib_ring
  | z :: a => by
    show K.add (K.mul z (K.mul (q2 K z) (q2 K z))) (p5 K (cat a r)) = K.add (K.add (K.mul z (K.mul (q2 K z) (q2 K z))) (p5 K a)) (p5 K r)
    rw [p5_cat r a]; lib_ring
theorem p6_cat (r : List R) : ∀ a : List R, p6 K (cat a r) = K.add (p6 K a) (p6 K r)
  | [] => by show p6 K r = K.add K.zero (p6 K r); lib_ring
  | z :: a => by
    show K.add (K.mul (q2 K z) (K.mul (q2 K z) (q2 K z))) (p6 K (cat a r)) = K.add (K.add (K.mul (q2 K z) (K.mul (q2 K z) (q2 K z))) (p6 K a)) (p6 K r)
    rw [p6_cat r a]; lib_ring

variable (O : ORing K)

theorem h4_nonneg_of (P1 P2 P3 P4 P5 P6 x y : R) (c : List R)
    (h1 : P1 = K.add x (K.add y (s1 K c))) (h2 : P2 = K.add (K.mul x x) (K.add (K.mul y y) (p2 K c)))
    (h3 : P3 = K.add (K.mul x (K.mul x x)) (K.add (K.mul y (K.mul y y)) (p3 K c)))
    (h4' : P4 = K.add (K.mul (q2 K x) (q2 K x)) (K.add (K.mul (q2 K y) (q2 K y)) (p4 K c)))
    (h5 : P5 = K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (K.add (K.mul y (K.mul (q2 K y) (q2 K y))) (p5 K c)))
    (h6 : P6 = K.add (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x))) (K.add (K.mul (q2 K y) (K.mul (q2 K y) (q2 K y))) (p6 K c))) :
    O.le K.zero (h4 K P1 P2 P3 P4 P5 P6 x y) := by
  have he3 := e3_id K c
  have hs := sq_s1 K c
  have hS1 := S1_id K (s1 K c) (e2 K c) c
  have hS2 := S2_id K (s1 K c) c
  have hS3 := S3_id K c
  have e : h4 K P1 P2 P3 P4 P5 P6 x y = K.mul (K.mul (sub K x y) (sub K x y))
      (K.add (K.add (K.add (K.mul (K.mul (castN K 6) (e3 K c)) (K.mul (castN K 6) (e3 K c)))
        (K.mul (castN K 12) (S1 K (s1 K c) (e2 K c) c))) (K.mul (castN K 12) (S2 K (s1 K c) c)))
        (K.mul (castN K 36) (S3 K c))) := by
    rw [h1, h2, h3, h4', h5, h6]; unfold h4 q2
    lib_lcz K [he3, hs, hS1, hS2, hS3]
      [K.neg (K.mul (K.mul (sub K x y) (sub K x y)) (K.add (K.mul (castN K 6) (e3 K c))
          (K.add (K.add (K.mul (s1 K c) (K.mul (s1 K c) (s1 K c))) (K.neg (K.mul (castN K 3) (K.mul (s1 K c) (p2 K c)))))
            (K.mul (castN K 2) (p3 K c))))),
       K.mul (K.mul (castN K 3) (K.mul (sub K x y) (sub K x y)))
         (K.add (K.add (K.mul (K.add (K.mul (castN K 4) (e2 K c))
               (K.add (K.add (K.mul (s1 K c) (s1 K c)) (K.neg (p2 K c))) (K.neg (K.add (e2 K c) (e2 K c))))) (p2 K c))
             (K.neg (K.mul (castN K 4) (K.mul (s1 K c) (p3 K c)))))
           (K.mul (castN K 4) (p4 K c))),
       K.neg (K.mul (castN K 12) (K.mul (sub K x y) (sub K x y))),
       K.neg (K.mul (castN K 6) (K.mul (sub K x y) (sub K x y))),
       K.neg (K.mul (castN K 6) (K.mul (sub K x y) (sub K x y)))]
  rw [e]
  exact O.mul_nonneg _ _ (sq_nn K O _)
    (nn_add K O (nn_add K O (nn_add K O (sq_nn K O _)
      (O.mul_nonneg _ _ (castN_nonneg K O 12) (S1_nonneg K O _ _ c)))
      (O.mul_nonneg _ _ (castN_nonneg K O 12) (S2_nonneg K O _ c)))
      (O.mul_nonneg _ _ (castN_nonneg K O 36) (S3_nonneg K O c)))

theorem inner_nonneg (P1 P2 P3 P4 P5 P6 x : R) : ∀ m : List R,
    (∀ y, y ∈ m → O.le K.zero (h4 K P1 P2 P3 P4 P5 P6 x y)) → O.le K.zero (inner K P1 P2 P3 P4 P5 P6 x m)
  | [], _ => O.le_refl _
  | y :: m, hm => nn_add K O (hm y (List.Mem.head _)) (inner_nonneg P1 P2 P3 P4 P5 P6 x m (fun z hz => hm z (List.Mem.tail _ hz)))

theorem pairs_nonneg (P1 P2 P3 P4 P5 P6 : R) : ∀ (l pre : List R),
    P1 = K.add (s1 K pre) (s1 K l) → P2 = K.add (p2 K pre) (p2 K l) → P3 = K.add (p3 K pre) (p3 K l) →
    P4 = K.add (p4 K pre) (p4 K l) → P5 = K.add (p5 K pre) (p5 K l) → P6 = K.add (p6 K pre) (p6 K l) →
    O.le K.zero (pairs K P1 P2 P3 P4 P5 P6 l)
  | [], _, _, _, _, _, _, _ => O.le_refl _
  | x :: l, pre, e1, e2, e3, e4, e5, e6 => by
    refine nn_add K O (inner_nonneg K O P1 P2 P3 P4 P5 P6 x l (fun y hy => ?_))
      (pairs_nonneg P1 P2 P3 P4 P5 P6 l (x :: pre) ?_ ?_ ?_ ?_ ?_ ?_)
    · obtain ⟨r, _, f1, f2, f3, f4, f5, f6⟩ := mem_front K hy
      refine h4_nonneg_of K O P1 P2 P3 P4 P5 P6 x y (cat pre r) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [e1, s1_cat]; show K.add (s1 K pre) (K.add x (s1 K l)) = _; rw [f1]; lib_ring
      · rw [e2, p2_cat]; show K.add (p2 K pre) (K.add (K.mul x x) (p2 K l)) = _; rw [f2]; lib_ring
      · rw [e3, p3_cat]; show K.add (p3 K pre) (K.add (K.mul x (K.mul x x)) (p3 K l)) = _; rw [f3]; lib_ring
      · rw [e4, p4_cat]; show K.add (p4 K pre) (K.add (K.mul (q2 K x) (q2 K x)) (p4 K l)) = _; rw [f4]; lib_ring
      · rw [e5, p5_cat]; show K.add (p5 K pre) (K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (p5 K l)) = _; rw [f5]; lib_ring
      · rw [e6, p6_cat]; show K.add (p6 K pre) (K.add (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x))) (p6 K l)) = _; rw [f6]; lib_ring
    · rw [e1]; show K.add (s1 K pre) (K.add x (s1 K l)) = K.add (K.add x (s1 K pre)) (s1 K l); lib_ring
    · rw [e2]; show K.add (p2 K pre) (K.add (K.mul x x) (p2 K l)) = K.add (K.add (K.mul x x) (p2 K pre)) (p2 K l); lib_ring
    · rw [e3]; show K.add (p3 K pre) (K.add (K.mul x (K.mul x x)) (p3 K l)) = K.add (K.add (K.mul x (K.mul x x)) (p3 K pre)) (p3 K l); lib_ring
    · rw [e4]; show K.add (p4 K pre) (K.add (K.mul (q2 K x) (q2 K x)) (p4 K l)) = K.add (K.add (K.mul (q2 K x) (q2 K x)) (p4 K pre)) (p4 K l); lib_ring
    · rw [e5]; show K.add (p5 K pre) (K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (p5 K l)) = K.add (K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (p5 K pre)) (p5 K l); lib_ring
    · rw [e6]; show K.add (p6 K pre) (K.add (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x))) (p6 K l)) = K.add (K.add (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x))) (p6 K pre)) (p6 K l); lib_ring

theorem pairs_self_nonneg (l : List R) :
    O.le K.zero (pairs K (s1 K l) (p2 K l) (p3 K l) (p4 K l) (p5 K l) (p6 K l) l) :=
  pairs_nonneg K O _ _ _ _ _ _ l [] (by show _ = K.add K.zero _; lib_ring) (by show _ = K.add K.zero _; lib_ring)
    (by show _ = K.add K.zero _; lib_ring) (by show _ = K.add K.zero _; lib_ring)
    (by show _ = K.add K.zero _; lib_ring) (by show _ = K.add K.zero _; lib_ring)

end LibNewtonK4Pos

#print axioms LibNewtonK4Pos.h4_nonneg_of
#print axioms LibNewtonK4Pos.pairs_nonneg
#print axioms LibNewtonK4Pos.pairs_self_nonneg

#print axioms LibNewtonK4Pos.p5_cat
#print axioms LibNewtonK4Pos.p6_cat
#print axioms LibNewtonK4Pos.inner_nonneg
