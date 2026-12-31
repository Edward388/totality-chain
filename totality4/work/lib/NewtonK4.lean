/-
  lib/NewtonK4.lean — T46 shared library (G1041d): Newton's fourth inequality for any number of variables.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0, no sign assumptions:
    newton_k4      for m + 4 numbers: 20(m+1) e₃ e₅ ≤ 16m e₄²
                   (Newton, k = 4: (e₄/C(n,4))² ≥ (e₃/C(n,3))(e₅/C(n,5)))
  Certificate: 16(n−4)e₄² − 20(n−3)e₃e₅
      = Σ_{i<j} (x_i−x_j)² [e₃(o)² + ⅓Σ_a (x_a e₂(o∖a))² + ⅓Σ_{a<b} (x_a x_b e₁(o∖{a,b}))² + Σ_{a<b<c} (x_a x_b x_c)²]
  (LibNewtonK4Sum: closed form of the pair sum; LibNewtonK4Pos: nonnegativity).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK4Pos

namespace LibNewtonK4
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibNewtonK4Prep LibNewtonK4Pos LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R) (O : ORing K)

theorem add_zero0 (x : R) : K.add x K.zero = x := by lib_ring

/-- **Newton's fourth inequality**: for m + 4 numbers, 20(m+1) e₃ e₅ ≤ 16m e₄². -/
theorem newton_k4 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 4) :
    O.le (K.mul (K.mul (castN K 20) (K.add (castN K m) K.one)) (K.mul (e3 K l) (e5 K l)))
      (K.mul (K.mul (castN K 16) (castN K m)) (K.mul (e4 K l) (e4 K l))) := by
  have hW := pairs_self_nonneg K O l
  have hf := LibNewtonK4Sum.pairs_full K (s1 K l) (p2 K l) (p3 K l) (p4 K l) (p5 K l) (p6 K l) l
  rw [LibNewtonK4Sum.full_eq, hl, LibRingZ.castN_add'] at hf
  have h3 := e3_id K l
  have h4 := e4_id K l
  have h5 := e5_id K l
  apply O.pos_cancel _ _ (castN K 72) (castN_nonneg K O 72) (castN_succ_ne_zero K O h10 71)
  have eq : K.mul (K.mul (K.mul (castN K 16) (castN K m)) (K.mul (e4 K l) (e4 K l))) (castN K 72)
      = K.add (K.mul (K.mul (K.mul (castN K 20) (K.add (castN K m) K.one)) (K.mul (e3 K l) (e5 K l))) (castN K 72))
          (K.add (LibNewtonK4Sum.pairs K (s1 K l) (p2 K l) (p3 K l) (p4 K l) (p5 K l) (p6 K l) l)
            (LibNewtonK4Sum.pairs K (s1 K l) (p2 K l) (p3 K l) (p4 K l) (p5 K l) (p6 K l) l)) := by
    lib_lcz K [h4, h5, h3, hf.symm]
      [K.mul (K.mul (castN K 2) (castN K m))
        (K.add (K.mul (castN K 24) (e4 K l))
          (K.add (K.add (K.add (K.add (K.mul (K.mul (s1 K l) (s1 K l)) (K.mul (s1 K l) (s1 K l)))
              (K.neg (K.mul (castN K 6) (K.mul (K.mul (s1 K l) (s1 K l)) (p2 K l)))))
              (K.mul (castN K 3) (K.mul (p2 K l) (p2 K l))))
              (K.mul (castN K 8) (K.mul (s1 K l) (p3 K l))))
            (K.neg (K.mul (castN K 6) (p4 K l))))),
       K.neg (K.mul (K.mul (castN K 2) (K.add (castN K m) K.one))
         (K.add (K.add (K.mul (s1 K l) (K.mul (s1 K l) (s1 K l))) (K.neg (K.mul (castN K 3) (K.mul (s1 K l) (p2 K l)))))
           (K.mul (castN K 2) (p3 K l)))),
       K.neg (K.mul (K.mul (castN K 2) (K.add (castN K m) K.one)) (K.mul (castN K 120) (e5 K l))),
       K.neg K.one]
  rw [eq]
  exact congr_le K O (add_zero0 K _) rfl
    (O.add_le_add _ _ _ _ (O.le_refl _) (LibNewtonK2.nn_add K O hW hW))

end LibNewtonK4

#print axioms LibNewtonK4.newton_k4

#print axioms LibNewtonK4.add_zero0
