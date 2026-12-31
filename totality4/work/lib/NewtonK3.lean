/-
  lib/NewtonK3.lean — T46 shared library (G1039d): Newton's third inequality for any number of variables.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0, no sign assumptions:
    newton_k3      for m + 3 numbers: 12(m+1) e₂ e₄ ≤ 9m e₃²
                   (Newton, k = 3: (e₃/C(n,3))² ≥ (e₂/C(n,2))(e₄/C(n,4)))
  Certificate: 9(n−3)e₃² − 12(n−2)e₂e₄
      = Σ_{i<j} (x_i−x_j)² [e₂(o)² + Σ_{a<b∈o} (x_a x_b)² + ½ Σ_{a∈o} (x_a e₁(o∖a))²],  o = the other numbers
  (pattern found numerically for n = 5…8; LibNewtonK3Sum: closed form of the pair sum, LibNewtonK3Pos: nonnegativity).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK3Pos

namespace LibNewtonK3
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibNewtonK3Sum LibNewtonK3Pos LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R) (O : ORing K)

theorem add_zero0 (x : R) : K.add x K.zero = x := by lib_ring

/-- **Newton's third inequality**: for m + 3 numbers, 12(m+1) e₂ e₄ ≤ 9m e₃². -/
theorem newton_k3 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 3) :
    O.le (K.mul (K.mul (castN K 12) (K.add (castN K m) K.one)) (K.mul (e2 K l) (e4 K l)))
      (K.mul (K.mul (castN K 9) (castN K m)) (K.mul (e3 K l) (e3 K l))) := by
  have hW := pairs_self_nonneg K O l
  have hf := LibNewtonK3Sum.pairs_full K (s1 K l) (p2 K l) (p3 K l) (p4 K l) l
  rw [LibNewtonK3Sum.full_eq, hl, LibRingZ.castN_add'] at hf
  have h2 := sq_s1 K l
  have h3 := e3_id K l
  have h4 := e4_id K l
  apply O.pos_cancel _ _ (castN K 8) (castN_nonneg K O 8) (castN_succ_ne_zero K O h10 7)
  have eq : K.mul (K.mul (K.mul (castN K 9) (castN K m)) (K.mul (e3 K l) (e3 K l))) (castN K 8)
      = K.add (K.mul (K.mul (K.mul (castN K 12) (K.add (castN K m) K.one)) (K.mul (e2 K l) (e4 K l))) (castN K 8))
          (K.add (LibNewtonK3Sum.pairs K (s1 K l) (p2 K l) (p3 K l) (p4 K l) l) (LibNewtonK3Sum.pairs K (s1 K l) (p2 K l) (p3 K l) (p4 K l) l)) := by
    lib_lcz K [h3, h4, h2, hf.symm]
      [K.mul (K.mul (castN K 2) (castN K m))
        (K.add (K.mul (castN K 6) (e3 K l))
          (K.add (K.add (K.mul (s1 K l) (K.mul (s1 K l) (s1 K l))) (K.neg (K.mul (castN K 3) (K.mul (s1 K l) (p2 K l)))))
            (K.mul (castN K 2) (p3 K l)))),
       K.neg (K.mul (K.mul (castN K 2) (K.add (castN K m) K.one)) (K.add (K.mul (s1 K l) (s1 K l)) (K.neg (p2 K l)))),
       K.mul (K.mul (castN K 2) (K.add (castN K m) K.one)) (K.mul (castN K 24) (e4 K l)),
       K.neg K.one]
  rw [eq]
  exact congr_le K O (add_zero0 K _) rfl
    (O.add_le_add _ _ _ _ (O.le_refl _) (LibNewtonK2.nn_add K O hW hW))

end LibNewtonK3

#print axioms LibNewtonK3.newton_k3

#print axioms LibNewtonK3.add_zero0
