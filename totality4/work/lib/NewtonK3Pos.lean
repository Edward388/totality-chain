/-
  lib/NewtonK3Pos.lean — T46 shared library (G1039c): nonnegativity of the pair sum for Newton's third inequality.

  Lists in a commutative ring:
    cat              own concatenation (no List.append lemmas)
    qq c             Σ_{a<b} (x_a x_b)²           qq_id: 2 qq = p₂² − p₄
    uT T c           Σ_a (x_a (T − x_a))²          uT_id: uT T c = T² p₂ − 2T p₃ + p₄
  Ordered commutative ring (YMChain.ORing):
    h_nonneg_of      P_k = x^k + y^k + p_k(c) (k = 1..4) ⇒ 0 ≤ h P x y        (h from LibNewtonK3Sum)
    pairs_nonneg     P_k = p_k(pre) + p_k(l) ⇒ 0 ≤ Σ_{i<j} h P x_i x_j;  in particular P = power sums of l
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK3Sum
import lib.LinCombZ

namespace LibNewtonK3Pos
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibNewtonK3Sum LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R)

def cat : List R → List R → List R
  | [], r => r
  | z :: a, r => z :: cat a r

theorem s1_cat (r : List R) : ∀ a : List R, s1 K (cat a r) = K.add (s1 K a) (s1 K r)
  | [] => by show s1 K r = K.add K.zero (s1 K r); lib_ring
  | z :: a => by show K.add z (s1 K (cat a r)) = K.add (K.add z (s1 K a)) (s1 K r); rw [s1_cat r a]; lib_ring
theorem p2_cat (r : List R) : ∀ a : List R, p2 K (cat a r) = K.add (p2 K a) (p2 K r)
  | [] => by show p2 K r = K.add K.zero (p2 K r); lib_ring
  | z :: a => by
    show K.add (K.mul z z) (p2 K (cat a r)) = K.add (K.add (K.mul z z) (p2 K a)) (p2 K r); rw [p2_cat r a]; lib_ring
theorem p3_cat (r : List R) : ∀ a : List R, p3 K (cat a r) = K.add (p3 K a) (p3 K r)
  | [] => by show p3 K r = K.add K.zero (p3 K r); lib_ring
  | z :: a => by
    show K.add (K.mul z (K.mul z z)) (p3 K (cat a r)) = K.add (K.add (K.mul z (K.mul z z)) (p3 K a)) (p3 K r)
    rw [p3_cat r a]; lib_ring
theorem p4_cat (r : List R) : ∀ a : List R, p4 K (cat a r) = K.add (p4 K a) (p4 K r)
  | [] => by show p4 K r = K.add K.zero (p4 K r); lib_ring
  | z :: a => by
    show K.add (K.mul (q2 K z) (q2 K z)) (p4 K (cat a r)) = K.add (K.add (K.mul (q2 K z) (q2 K z)) (p4 K a)) (p4 K r)
    rw [p4_cat r a]; lib_ring

def qq : List R → R
  | [] => K.zero
  | z :: c => K.add (K.mul (K.mul z z) (p2 K c)) (qq c)

theorem qq_id : ∀ c : List R, K.mul (castN K 2) (qq K c) = K.add (K.mul (p2 K c) (p2 K c)) (K.neg (p4 K c))
  | [] => by show K.mul (castN K 2) K.zero = K.add (K.mul K.zero K.zero) (K.neg K.zero); lib_ring
  | z :: c => by
    show K.mul (castN K 2) (K.add (K.mul (K.mul z z) (p2 K c)) (qq K c))
      = K.add (K.mul (K.add (K.mul z z) (p2 K c)) (K.add (K.mul z z) (p2 K c))) (K.neg (K.add (K.mul (q2 K z) (q2 K z)) (p4 K c)))
    have ih := qq_id c
    unfold q2; lib_lcz K [ih] [K.one]

def uT (T : R) : List R → R
  | [] => K.zero
  | z :: c => K.add (K.mul (K.mul z (sub K T z)) (K.mul z (sub K T z))) (uT T c)

theorem uT_id (T : R) : ∀ c : List R, uT K T c
    = K.add (K.add (K.mul (K.mul T T) (p2 K c)) (K.neg (K.mul (castN K 2) (K.mul T (p3 K c))))) (p4 K c)
  | [] => by show K.zero = K.add (K.add (K.mul (K.mul T T) K.zero) (K.neg (K.mul (castN K 2) (K.mul T K.zero)))) K.zero; lib_ring
  | z :: c => by
    show K.add (K.mul (K.mul z (sub K T z)) (K.mul z (sub K T z))) (uT K T c)
      = K.add (K.add (K.mul (K.mul T T) (K.add (K.mul z z) (p2 K c))) (K.neg (K.mul (castN K 2) (K.mul T (K.add (K.mul z (K.mul z z)) (p3 K c))))))
          (K.add (K.mul (q2 K z) (q2 K z)) (p4 K c))
    rw [uT_id T c]; unfold q2; lib_ring

variable (O : ORing K)

theorem qq_nonneg : ∀ c : List R, O.le K.zero (qq K c)
  | [] => O.le_refl _
  | z :: c => nn_add K O (O.mul_nonneg _ _ (sq_nn K O z) (p2_nonneg K O c)) (qq_nonneg c)

theorem uT_nonneg (T : R) : ∀ c : List R, O.le K.zero (uT K T c)
  | [] => O.le_refl _
  | _ :: c => nn_add K O (sq_nn K O _) (uT_nonneg T c)

theorem h_nonneg_of (P1 P2 P3 P4 x y : R) (c : List R)
    (h1 : P1 = K.add x (K.add y (s1 K c))) (h2 : P2 = K.add (K.mul x x) (K.add (K.mul y y) (p2 K c)))
    (h3 : P3 = K.add (K.mul x (K.mul x x)) (K.add (K.mul y (K.mul y y)) (p3 K c)))
    (h4 : P4 = K.add (K.mul (K.mul x x) (K.mul x x)) (K.add (K.mul (K.mul y y) (K.mul y y)) (p4 K c))) :
    O.le K.zero (h K P1 P2 P3 P4 x y) := by
  have hq := qq_id K c
  have hu := uT_id K (s1 K c) c
  have e : h K P1 P2 P3 P4 x y = K.mul (K.mul (sub K x y) (sub K x y))
      (K.add (K.add (K.mul (K.add (K.mul (s1 K c) (s1 K c)) (K.neg (p2 K c))) (K.add (K.mul (s1 K c) (s1 K c)) (K.neg (p2 K c))))
        (K.mul (castN K 4) (qq K c))) (K.mul (castN K 2) (uT K (s1 K c) c))) := by
    rw [h1, h2, h3, h4]; unfold h
    lib_lcz K [hq, hu] [K.neg (K.mul (castN K 2) (K.mul (sub K x y) (sub K x y))),
      K.neg (K.mul (castN K 2) (K.mul (sub K x y) (sub K x y)))]
  rw [e]
  exact O.mul_nonneg _ _ (sq_nn K O _)
    (nn_add K O (nn_add K O (sq_nn K O _) (O.mul_nonneg _ _ (castN_nonneg K O 4) (qq_nonneg K O c)))
      (O.mul_nonneg _ _ (castN_nonneg K O 2) (uT_nonneg K O _ c)))

theorem inner_nonneg (P1 P2 P3 P4 x : R) : ∀ m : List R, (∀ y, y ∈ m → O.le K.zero (h K P1 P2 P3 P4 x y)) →
    O.le K.zero (inner K P1 P2 P3 P4 x m)
  | [], _ => O.le_refl _
  | y :: m, hm => nn_add K O (hm y (List.Mem.head _)) (inner_nonneg P1 P2 P3 P4 x m (fun z hz => hm z (List.Mem.tail _ hz)))

theorem pairs_nonneg (P1 P2 P3 P4 : R) : ∀ (l pre : List R),
    P1 = K.add (s1 K pre) (s1 K l) → P2 = K.add (p2 K pre) (p2 K l) →
    P3 = K.add (p3 K pre) (p3 K l) → P4 = K.add (p4 K pre) (p4 K l) →
    O.le K.zero (pairs K P1 P2 P3 P4 l)
  | [], _, _, _, _, _ => O.le_refl _
  | x :: l, pre, e1, e2, e3, e4 => by
    refine nn_add K O (inner_nonneg K O P1 P2 P3 P4 x l (fun y hy => ?_))
      (pairs_nonneg P1 P2 P3 P4 l (x :: pre) ?_ ?_ ?_ ?_)
    · obtain ⟨r, _, f1, f2, f3, f4, _, _⟩ := mem_front K hy
      refine h_nonneg_of K O P1 P2 P3 P4 x y (cat pre r) ?_ ?_ ?_ ?_
      · rw [e1, s1_cat]; show K.add (s1 K pre) (K.add x (s1 K l)) = _; rw [f1]; lib_ring
      · rw [e2, p2_cat]; show K.add (p2 K pre) (K.add (K.mul x x) (p2 K l)) = _; rw [f2]; lib_ring
      · rw [e3, p3_cat]; show K.add (p3 K pre) (K.add (K.mul x (K.mul x x)) (p3 K l)) = _; rw [f3]; lib_ring
      · rw [e4, p4_cat]; show K.add (p4 K pre) (K.add (K.mul (q2 K x) (q2 K x)) (p4 K l)) = _; rw [f4]; unfold q2; lib_ring
    · rw [e1]; show _ = K.add (K.add x (s1 K pre)) (s1 K l); show K.add (s1 K pre) (K.add x (s1 K l)) = _; lib_ring
    · rw [e2]; show K.add (p2 K pre) (K.add (K.mul x x) (p2 K l)) = K.add (K.add (K.mul x x) (p2 K pre)) (p2 K l); lib_ring
    · rw [e3]; show K.add (p3 K pre) (K.add (K.mul x (K.mul x x)) (p3 K l)) = K.add (K.add (K.mul x (K.mul x x)) (p3 K pre)) (p3 K l); lib_ring
    · rw [e4]; show K.add (p4 K pre) (K.add (K.mul (q2 K x) (q2 K x)) (p4 K l)) = K.add (K.add (K.mul (q2 K x) (q2 K x)) (p4 K pre)) (p4 K l); lib_ring

/-- The pair sum with the list's own power sums is nonnegative. -/
theorem pairs_self_nonneg (l : List R) :
    O.le K.zero (pairs K (s1 K l) (p2 K l) (p3 K l) (p4 K l) l) :=
  pairs_nonneg K O _ _ _ _ l [] (by show _ = K.add K.zero _; lib_ring) (by show _ = K.add K.zero _; lib_ring)
    (by show _ = K.add K.zero _; lib_ring) (by show _ = K.add K.zero _; lib_ring)

end LibNewtonK3Pos

#print axioms LibNewtonK3Pos.qq_id
#print axioms LibNewtonK3Pos.uT_id
#print axioms LibNewtonK3Pos.h_nonneg_of
#print axioms LibNewtonK3Pos.pairs_nonneg
#print axioms LibNewtonK3Pos.pairs_self_nonneg

#print axioms LibNewtonK3Pos.s1_cat
#print axioms LibNewtonK3Pos.p2_cat
#print axioms LibNewtonK3Pos.p3_cat
#print axioms LibNewtonK3Pos.p4_cat
#print axioms LibNewtonK3Pos.qq_nonneg
#print axioms LibNewtonK3Pos.uT_nonneg
#print axioms LibNewtonK3Pos.inner_nonneg
