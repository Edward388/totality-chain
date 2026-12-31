/-
  lib/NewtonK5.lean — T46 shared library (G1048e): Newton's fifth inequality for any number of variables.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0, no sign assumptions:
    newton_k5      for m + 5 numbers: 30(m+1) e₄ e₆ ≤ 25m e₅²
                   (Newton, k = 5: (e₅/C(n,5))² ≥ (e₄/C(n,4))(e₆/C(n,6)))
  Certificate: 25(n−5)e₅² − 30(n−4)e₄e₆ = Σ_{i<j} (x_i−x_j)² [e₄(o)² + ¼Σ_a(x_a e₃(o∖a))² + ⅙Σ_{a<b}(x_a x_b e₂(o∖ab))²
      + ¼Σ_{a<b<c}(x_a x_b x_c e₁(o∖abc))² + Σ_{|A|=4} Π_A x²]
  (LibNewtonK5Sum: closed form; LibNewtonK5Pos: nonnegativity). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK5Pos

namespace LibNewtonK5
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibNewtonK4Prep LibNewtonK5Prep LibNewtonK5Pos LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R) (O : ORing K)

theorem add_zero0 (x : R) : K.add x K.zero = x := by lib_ring

/-- **Newton's fifth inequality**: for m + 5 numbers, 30(m+1) e₄ e₆ ≤ 25m e₅². -/
theorem newton_k5 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 5) :
    O.le (K.mul (K.mul (castN K 30) (K.add (castN K m) K.one)) (K.mul (e4 K l) (e6 K l)))
      (K.mul (K.mul (castN K 25) (castN K m)) (K.mul (e5 K l) (e5 K l))) := by
  have hW := pairs_self_nonneg K O l
  have hf := LibNewtonK5Sum.pairs_full K (s1 K l) (p2 K l) (p3 K l) (p4 K l) (p5 K l) (p6 K l) (p7 K l) (p8 K l) l
  rw [LibNewtonK5Sum.full_eq, hl, LibRingZ.castN_add'] at hf
  have h4 := e4_id K l
  have h5 := e5_id K l
  have h6 := e6_id K l
  unfold E6P at h6
  apply O.pos_cancel _ _ (castN K 1152) (castN_nonneg K O 1152) (castN_succ_ne_zero K O h10 1151)
  have eq : K.mul (K.mul (K.mul (castN K 25) (castN K m)) (K.mul (e5 K l) (e5 K l))) (castN K 1152)
      = K.add (K.mul (K.mul (K.mul (castN K 30) (K.add (castN K m) K.one)) (K.mul (e4 K l) (e6 K l))) (castN K 1152))
          (K.add (LibNewtonK5Sum.pairs K (s1 K l) (p2 K l) (p3 K l) (p4 K l) (p5 K l) (p6 K l) (p7 K l) (p8 K l) l)
            (LibNewtonK5Sum.pairs K (s1 K l) (p2 K l) (p3 K l) (p4 K l) (p5 K l) (p6 K l) (p7 K l) (p8 K l) l)) := by
    lib_lcz K [h5, h4, h6, hf.symm]
      [K.mul (K.mul (castN K 2) (castN K m))
        (K.add (K.mul (castN K 120) (e5 K l))
          (K.add (K.add (K.add (K.add (K.add (K.add
            (K.mul (K.mul (s1 K l) (s1 K l)) (K.mul (s1 K l) (K.mul (s1 K l) (s1 K l))))
            (K.neg (K.mul (castN K 10) (K.mul (K.mul (s1 K l) (K.mul (s1 K l) (s1 K l))) (p2 K l)))))
            (K.mul (castN K 15) (K.mul (s1 K l) (K.mul (p2 K l) (p2 K l)))))
            (K.mul (castN K 20) (K.mul (K.mul (s1 K l) (s1 K l)) (p3 K l))))
            (K.neg (K.mul (castN K 20) (K.mul (p2 K l) (p3 K l)))))
            (K.neg (K.mul (castN K 30) (K.mul (s1 K l) (p4 K l)))))
            (K.mul (castN K 24) (p5 K l)))),
       K.neg (K.mul (K.mul (castN K 2) (K.add (castN K m) K.one)) (K.mul (castN K 720) (e6 K l))),
       K.neg (K.mul (K.mul (castN K 2) (K.add (castN K m) K.one))
         (K.add (K.add (K.add (K.add (K.mul (K.mul (s1 K l) (s1 K l)) (K.mul (s1 K l) (s1 K l)))
           (K.neg (K.mul (castN K 6) (K.mul (K.mul (s1 K l) (s1 K l)) (p2 K l)))))
           (K.mul (castN K 3) (K.mul (p2 K l) (p2 K l))))
           (K.mul (castN K 8) (K.mul (s1 K l) (p3 K l))))
           (K.neg (K.mul (castN K 6) (p4 K l))))),
       K.neg K.one]
  rw [eq]
  exact congr_le K O (add_zero0 K _) rfl
    (O.add_le_add _ _ _ _ (O.le_refl _) (LibNewtonK2.nn_add K O hW hW))

end LibNewtonK5

#print axioms LibNewtonK5.newton_k5

#print axioms LibNewtonK5.add_zero0
