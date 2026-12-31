/-
  lib/NewtonK5Pos.lean — T46 shared library (G1048d): nonnegativity of the pair sum for Newton's fifth inequality.

  Ordered commutative ring (YMChain.ORing):
    h5_nonneg_of      P_k = x^k + y^k + p_k(c) (k = 1..8) ⇒
                      h5 P x y = (x−y)² ((24e₄(c))² + 144 T1 + 96 T2 + 144 T3 + 576 E4sq) ≥ 0
                      (lib_lcz coefficients found by successive polynomial division, all integral)
    pairs_nonneg, pairs_self_nonneg   as for k = 3, 4
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK5Sum
import lib.NewtonK4Pos

namespace LibNewtonK5Pos
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibNewtonK3Pos LibNewtonK4Prep LibNewtonK5Prep LibNewtonK5PrepB LibNewtonK5Sum LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R)

theorem p7_cat (r : List R) : ∀ a : List R, p7 K (cat a r) = K.add (p7 K a) (p7 K r)
  | [] => by show p7 K r = K.add K.zero (p7 K r); lib_ring
  | z :: a => by
    show K.add (K.mul z (K.mul (q2 K z) (K.mul (q2 K z) (q2 K z)))) (p7 K (cat a r)) = K.add (K.add (K.mul z (K.mul (q2 K z) (K.mul (q2 K z) (q2 K z)))) (p7 K a)) (p7 K r)
    rw [p7_cat r a]; lib_ring
theorem p8_cat (r : List R) : ∀ a : List R, p8 K (cat a r) = K.add (p8 K a) (p8 K r)
  | [] => by show p8 K r = K.add K.zero (p8 K r); lib_ring
  | z :: a => by
    show K.add (K.mul (K.mul (q2 K z) (q2 K z)) (K.mul (q2 K z) (q2 K z))) (p8 K (cat a r)) = K.add (K.add (K.mul (K.mul (q2 K z) (q2 K z)) (K.mul (q2 K z) (q2 K z))) (p8 K a)) (p8 K r)
    rw [p8_cat r a]; lib_ring

variable (O : ORing K)

theorem h5_nonneg_of (P1 P2 P3 P4 P5 P6 P7 P8 x y : R) (c : List R)
    (hP1 : P1 = K.add x (K.add y (s1 K c)))
    (hP2 : P2 = K.add (K.mul x x) (K.add (K.mul y y) (p2 K c)))
    (hP3 : P3 = K.add (K.mul x (K.mul x x)) (K.add (K.mul y (K.mul y y)) (p3 K c)))
    (hP4 : P4 = K.add (K.mul (q2 K x) (q2 K x)) (K.add (K.mul (q2 K y) (q2 K y)) (p4 K c)))
    (hP5 : P5 = K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (K.add (K.mul y (K.mul (q2 K y) (q2 K y))) (p5 K c)))
    (hP6 : P6 = K.add (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x))) (K.add (K.mul (q2 K y) (K.mul (q2 K y) (q2 K y))) (p6 K c)))
    (hP7 : P7 = K.add (K.mul x (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x)))) (K.add (K.mul y (K.mul (q2 K y) (K.mul (q2 K y) (q2 K y)))) (p7 K c)))
    (hP8 : P8 = K.add (K.mul (K.mul (q2 K x) (q2 K x)) (K.mul (q2 K x) (q2 K x))) (K.add (K.mul (K.mul (q2 K y) (q2 K y)) (K.mul (q2 K y) (q2 K y))) (p8 K c))) :
    O.le K.zero (h5 K P1 P2 P3 P4 P5 P6 P7 P8 x y) := by
  have hT1 := T1_id K (s1 K c) (e2 K c) (e3 K c) c
  have hT2 := T2_id K (s1 K c) (e2 K c) c
  have hT3 := T3_id K (s1 K c) c
  have hE4 := E4sq_id K c
  have he4 := e4_id K c
  have he3 := e3_id K c
  have hs := sq_s1 K c
  have e : h5 K P1 P2 P3 P4 P5 P6 P7 P8 x y = K.mul (K.mul (sub K x y) (sub K x y)) (K.add (K.add (K.add (K.add (K.mul (K.mul (castN K 24) (e4 K c)) (K.mul (castN K 24) (e4 K c))) (K.mul (castN K 144) (T1 K (s1 K c) (e2 K c) (e3 K c) c))) (K.mul (castN K 96) (T2 K (s1 K c) (e2 K c) c))) (K.mul (castN K 144) (T3 K (s1 K c) c))) (K.mul (castN K 576) (E4sq K c))) := by
    unfold T1P at hT1; rw [hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8]; unfold h5 q2
    lib_lcz K [hT1, hT2, hT3, hE4, he4, he3, hs]
      [(K.add (K.add (K.neg (K.mul (castN K 144) (K.mul y y))) (K.mul (castN K 288) (K.mul x y))) (K.neg (K.mul (castN K 144) (K.mul x x)))),
       (K.add (K.add (K.neg (K.mul (castN K 48) (K.mul y y))) (K.mul (castN K 96) (K.mul x y))) (K.neg (K.mul (castN K 48) (K.mul x x)))),
       (K.add (K.add (K.neg (K.mul (castN K 24) (K.mul y y))) (K.mul (castN K 48) (K.mul x y))) (K.neg (K.mul (castN K 24) (K.mul x x)))),
       (K.add (K.add (K.neg (K.mul (castN K 24) (K.mul y y))) (K.mul (castN K 48) (K.mul x y))) (K.neg (K.mul (castN K 24) (K.mul x x)))),
       (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.neg (K.mul (castN K 24) (K.mul (K.mul y y) (e4 K c)))) (K.mul (castN K 6) (K.mul (K.mul y y) (p4 K c)))) (K.neg (K.mul (castN K 3) (K.mul (K.mul y y) (K.mul (p2 K c) (p2 K c)))))) (K.neg (K.mul (castN K 8) (K.mul (K.mul (K.mul y y) (s1 K c)) (p3 K c))))) (K.mul (castN K 6) (K.mul (K.mul (K.mul y y) (K.mul (s1 K c) (s1 K c))) (p2 K c)))) (K.neg (K.mul (K.mul y y) (K.mul (s1 K c) (K.mul (s1 K c) (K.mul (s1 K c) (s1 K c))))))) (K.mul (castN K 48) (K.mul (K.mul x y) (e4 K c)))) (K.neg (K.mul (castN K 12) (K.mul (K.mul x y) (p4 K c))))) (K.mul (castN K 6) (K.mul (K.mul x y) (K.mul (p2 K c) (p2 K c))))) (K.mul (castN K 16) (K.mul (K.mul (K.mul x y) (s1 K c)) (p3 K c)))) (K.neg (K.mul (castN K 12) (K.mul (K.mul (K.mul x y) (K.mul (s1 K c) (s1 K c))) (p2 K c))))) (K.mul (castN K 2) (K.mul (K.mul x y) (K.mul (s1 K c) (K.mul (s1 K c) (K.mul (s1 K c) (s1 K c))))))) (K.neg (K.mul (castN K 24) (K.mul (K.mul x x) (e4 K c))))) (K.mul (castN K 6) (K.mul (K.mul x x) (p4 K c)))) (K.neg (K.mul (castN K 3) (K.mul (K.mul x x) (K.mul (p2 K c) (p2 K c)))))) (K.neg (K.mul (castN K 8) (K.mul (K.mul (K.mul x x) (s1 K c)) (p3 K c))))) (K.mul (castN K 6) (K.mul (K.mul (K.mul x x) (K.mul (s1 K c) (s1 K c))) (p2 K c)))) (K.neg (K.mul (K.mul x x) (K.mul (s1 K c) (K.mul (s1 K c) (K.mul (s1 K c) (s1 K c))))))),
       (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (castN K 48) (K.mul (K.mul y y) (p5 K c))) (K.mul (castN K 48) (K.mul (K.mul (K.mul y y) (p3 K c)) (e2 K c)))) (K.neg (K.mul (castN K 24) (K.mul (K.mul (K.mul y y) (p2 K c)) (e3 K c))))) (K.neg (K.mul (castN K 8) (K.mul (K.mul (K.mul y y) (p2 K c)) (p3 K c))))) (K.neg (K.mul (castN K 48) (K.mul (K.mul (K.mul y y) (s1 K c)) (p4 K c))))) (K.mul (castN K 12) (K.mul (K.mul (K.mul y y) (s1 K c)) (K.mul (p2 K c) (p2 K c))))) (K.neg (K.mul (castN K 4) (K.mul (K.mul (K.mul y y) (K.mul (s1 K c) (K.mul (s1 K c) (s1 K c)))) (p2 K c))))) (K.neg (K.mul (castN K 96) (K.mul (K.mul x y) (p5 K c))))) (K.neg (K.mul (castN K 96) (K.mul (K.mul (K.mul x y) (p3 K c)) (e2 K c))))) (K.mul (castN K 48) (K.mul (K.mul (K.mul x y) (p2 K c)) (e3 K c)))) (K.mul (castN K 16) (K.mul (K.mul (K.mul x y) (p2 K c)) (p3 K c)))) (K.mul (castN K 96) (K.mul (K.mul (K.mul x y) (s1 K c)) (p4 K c)))) (K.neg (K.mul (castN K 24) (K.mul (K.mul (K.mul x y) (s1 K c)) (K.mul (p2 K c) (p2 K c)))))) (K.mul (castN K 8) (K.mul (K.mul (K.mul x y) (K.mul (s1 K c) (K.mul (s1 K c) (s1 K c)))) (p2 K c)))) (K.mul (castN K 48) (K.mul (K.mul x x) (p5 K c)))) (K.mul (castN K 48) (K.mul (K.mul (K.mul x x) (p3 K c)) (e2 K c)))) (K.neg (K.mul (castN K 24) (K.mul (K.mul (K.mul x x) (p2 K c)) (e3 K c))))) (K.neg (K.mul (castN K 8) (K.mul (K.mul (K.mul x x) (p2 K c)) (p3 K c))))) (K.neg (K.mul (castN K 48) (K.mul (K.mul (K.mul x x) (s1 K c)) (p4 K c))))) (K.mul (castN K 12) (K.mul (K.mul (K.mul x x) (s1 K c)) (K.mul (p2 K c) (p2 K c))))) (K.neg (K.mul (castN K 4) (K.mul (K.mul (K.mul x x) (K.mul (s1 K c) (K.mul (s1 K c) (s1 K c)))) (p2 K c))))),
       (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (castN K 48) (K.mul (K.mul (K.mul y y) (p4 K c)) (e2 K c))) (K.mul (castN K 72) (K.mul (K.mul (K.mul y y) (p2 K c)) (p4 K c)))) (K.mul (castN K 24) (K.mul (K.mul (K.mul y y) (K.mul (p2 K c) (p2 K c))) (e2 K c)))) (K.neg (K.mul (castN K 12) (K.mul (K.mul y y) (K.mul (p2 K c) (K.mul (p2 K c) (p2 K c))))))) (K.neg (K.mul (castN K 48) (K.mul (K.mul (K.mul y y) (s1 K c)) (p5 K c))))) (K.neg (K.mul (castN K 24) (K.mul (K.mul (K.mul (K.mul y y) (s1 K c)) (p2 K c)) (p3 K c))))) (K.mul (castN K 24) (K.mul (K.mul (K.mul y y) (K.mul (s1 K c) (s1 K c))) (p4 K c)))) (K.mul (castN K 12) (K.mul (K.mul (K.mul y y) (K.mul (s1 K c) (s1 K c))) (K.mul (p2 K c) (p2 K c))))) (K.neg (K.mul (castN K 24) (K.mul (K.mul (K.mul y y) (K.mul (s1 K c) (K.mul (s1 K c) (s1 K c)))) (p3 K c))))) (K.neg (K.mul (castN K 96) (K.mul (K.mul (K.mul x y) (p4 K c)) (e2 K c))))) (K.neg (K.mul (castN K 144) (K.mul (K.mul (K.mul x y) (p2 K c)) (p4 K c))))) (K.neg (K.mul (castN K 48) (K.mul (K.mul (K.mul x y) (K.mul (p2 K c) (p2 K c))) (e2 K c))))) (K.mul (castN K 24) (K.mul (K.mul x y) (K.mul (p2 K c) (K.mul (p2 K c) (p2 K c)))))) (K.mul (castN K 96) (K.mul (K.mul (K.mul x y) (s1 K c)) (p5 K c)))) (K.mul (castN K 48) (K.mul (K.mul (K.mul (K.mul x y) (s1 K c)) (p2 K c)) (p3 K c)))) (K.neg (K.mul (castN K 48) (K.mul (K.mul (K.mul x y) (K.mul (s1 K c) (s1 K c))) (p4 K c))))) (K.neg (K.mul (castN K 24) (K.mul (K.mul (K.mul x y) (K.mul (s1 K c) (s1 K c))) (K.mul (p2 K c) (p2 K c)))))) (K.mul (castN K 48) (K.mul (K.mul (K.mul x y) (K.mul (s1 K c) (K.mul (s1 K c) (s1 K c)))) (p3 K c)))) (K.mul (castN K 48) (K.mul (K.mul (K.mul x x) (p4 K c)) (e2 K c)))) (K.mul (castN K 72) (K.mul (K.mul (K.mul x x) (p2 K c)) (p4 K c)))) (K.mul (castN K 24) (K.mul (K.mul (K.mul x x) (K.mul (p2 K c) (p2 K c))) (e2 K c)))) (K.neg (K.mul (castN K 12) (K.mul (K.mul x x) (K.mul (p2 K c) (K.mul (p2 K c) (p2 K c))))))) (K.neg (K.mul (castN K 48) (K.mul (K.mul (K.mul x x) (s1 K c)) (p5 K c))))) (K.neg (K.mul (castN K 24) (K.mul (K.mul (K.mul (K.mul x x) (s1 K c)) (p2 K c)) (p3 K c))))) (K.mul (castN K 24) (K.mul (K.mul (K.mul x x) (K.mul (s1 K c) (s1 K c))) (p4 K c)))) (K.mul (castN K 12) (K.mul (K.mul (K.mul x x) (K.mul (s1 K c) (s1 K c))) (K.mul (p2 K c) (p2 K c))))) (K.neg (K.mul (castN K 24) (K.mul (K.mul (K.mul x x) (K.mul (s1 K c) (K.mul (s1 K c) (s1 K c)))) (p3 K c)))))]
  rw [e]
  exact O.mul_nonneg _ _ (sq_nn K O _)
    (nn_add K O (nn_add K O (nn_add K O (nn_add K O (sq_nn K O _)
      (O.mul_nonneg _ _ (castN_nonneg K O 144) (T1_nonneg K O _ _ _ c)))
      (O.mul_nonneg _ _ (castN_nonneg K O 96) (T2_nonneg K O _ _ c)))
      (O.mul_nonneg _ _ (castN_nonneg K O 144) (T3_nonneg K O _ c)))
      (O.mul_nonneg _ _ (castN_nonneg K O 576) (E4sq_nonneg K O c)))

theorem inner_nonneg (P1 P2 P3 P4 P5 P6 P7 P8 x : R) : ∀ m : List R,
    (∀ y, y ∈ m → O.le K.zero (h5 K P1 P2 P3 P4 P5 P6 P7 P8 x y)) → O.le K.zero (inner K P1 P2 P3 P4 P5 P6 P7 P8 x m)
  | [], _ => O.le_refl _
  | y :: m, hm => nn_add K O (hm y (List.Mem.head _)) (inner_nonneg P1 P2 P3 P4 P5 P6 P7 P8 x m (fun z hz => hm z (List.Mem.tail _ hz)))

theorem pairs_nonneg (P1 P2 P3 P4 P5 P6 P7 P8 : R) : ∀ (l pre : List R),
    P1 = K.add (s1 K pre) (s1 K l) → P2 = K.add (p2 K pre) (p2 K l) → P3 = K.add (p3 K pre) (p3 K l) → P4 = K.add (p4 K pre) (p4 K l) → P5 = K.add (p5 K pre) (p5 K l) → P6 = K.add (p6 K pre) (p6 K l) → P7 = K.add (p7 K pre) (p7 K l) → P8 = K.add (p8 K pre) (p8 K l) →
    O.le K.zero (pairs K P1 P2 P3 P4 P5 P6 P7 P8 l)
  | [], _, _, _, _, _, _, _, _, _ => O.le_refl _
  | x :: l, pre, e1, e2, e3, e4, e5, e6, e7, e8 => by
    refine nn_add K O (inner_nonneg K O P1 P2 P3 P4 P5 P6 P7 P8 x l (fun y hy => ?_))
      (pairs_nonneg P1 P2 P3 P4 P5 P6 P7 P8 l (x :: pre) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · obtain ⟨r, ⟨_, f1, f2, f3, f4, f5, f6⟩, f7, f8⟩ := mem_front8 K hy
      refine h5_nonneg_of K O P1 P2 P3 P4 P5 P6 P7 P8 x y (cat pre r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [e1, s1_cat]; show K.add (s1 K pre) (K.add x (s1 K l)) = _; rw [f1]; lib_ring
      · rw [e2, p2_cat]; show K.add (p2 K pre) (K.add (K.mul x x) (p2 K l)) = _; rw [f2]; lib_ring
      · rw [e3, p3_cat]; show K.add (p3 K pre) (K.add (K.mul x (K.mul x x)) (p3 K l)) = _; rw [f3]; lib_ring
      · rw [e4, p4_cat]; show K.add (p4 K pre) (K.add (K.mul (q2 K x) (q2 K x)) (p4 K l)) = _; rw [f4]; lib_ring
      · rw [e5, LibNewtonK4Pos.p5_cat]; show K.add (p5 K pre) (K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (p5 K l)) = _; rw [f5]; lib_ring
      · rw [e6, LibNewtonK4Pos.p6_cat]; show K.add (p6 K pre) (K.add (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x))) (p6 K l)) = _; rw [f6]; lib_ring
      · rw [e7, p7_cat]; show K.add (p7 K pre) (K.add (K.mul x (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x)))) (p7 K l)) = _; rw [f7]; lib_ring
      · rw [e8, p8_cat]; show K.add (p8 K pre) (K.add (K.mul (K.mul (q2 K x) (q2 K x)) (K.mul (q2 K x) (q2 K x))) (p8 K l)) = _; rw [f8]; lib_ring
    · rw [e1]; show K.add (s1 K pre) (K.add x (s1 K l)) = K.add (K.add x (s1 K pre)) (s1 K l); lib_ring
    · rw [e2]; show K.add (p2 K pre) (K.add (K.mul x x) (p2 K l)) = K.add (K.add (K.mul x x) (p2 K pre)) (p2 K l); lib_ring
    · rw [e3]; show K.add (p3 K pre) (K.add (K.mul x (K.mul x x)) (p3 K l)) = K.add (K.add (K.mul x (K.mul x x)) (p3 K pre)) (p3 K l); lib_ring
    · rw [e4]; show K.add (p4 K pre) (K.add (K.mul (q2 K x) (q2 K x)) (p4 K l)) = K.add (K.add (K.mul (q2 K x) (q2 K x)) (p4 K pre)) (p4 K l); lib_ring
    · rw [e5]; show K.add (p5 K pre) (K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (p5 K l)) = K.add (K.add (K.mul x (K.mul (q2 K x) (q2 K x))) (p5 K pre)) (p5 K l); lib_ring
    · rw [e6]; show K.add (p6 K pre) (K.add (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x))) (p6 K l)) = K.add (K.add (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x))) (p6 K pre)) (p6 K l); lib_ring
    · rw [e7]; show K.add (p7 K pre) (K.add (K.mul x (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x)))) (p7 K l)) = K.add (K.add (K.mul x (K.mul (q2 K x) (K.mul (q2 K x) (q2 K x)))) (p7 K pre)) (p7 K l); lib_ring
    · rw [e8]; show K.add (p8 K pre) (K.add (K.mul (K.mul (q2 K x) (q2 K x)) (K.mul (q2 K x) (q2 K x))) (p8 K l)) = K.add (K.add (K.mul (K.mul (q2 K x) (q2 K x)) (K.mul (q2 K x) (q2 K x))) (p8 K pre)) (p8 K l); lib_ring

theorem pairs_self_nonneg (l : List R) :
    O.le K.zero (pairs K (s1 K l) (p2 K l) (p3 K l) (p4 K l) (p5 K l) (p6 K l) (p7 K l) (p8 K l) l) :=
  pairs_nonneg K O _ _ _ _ _ _ _ _ l [] (by show _ = K.add K.zero _; lib_ring) (by show _ = K.add K.zero _; lib_ring)
    (by show _ = K.add K.zero _; lib_ring) (by show _ = K.add K.zero _; lib_ring)
    (by show _ = K.add K.zero _; lib_ring) (by show _ = K.add K.zero _; lib_ring)
    (by show _ = K.add K.zero _; lib_ring) (by show _ = K.add K.zero _; lib_ring)

end LibNewtonK5Pos

#print axioms LibNewtonK5Pos.h5_nonneg_of
#print axioms LibNewtonK5Pos.pairs_self_nonneg

#print axioms LibNewtonK5Pos.p7_cat
#print axioms LibNewtonK5Pos.p8_cat
#print axioms LibNewtonK5Pos.inner_nonneg
#print axioms LibNewtonK5Pos.pairs_nonneg
