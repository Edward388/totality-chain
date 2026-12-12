/-
  lib/LigPerturb.lean — T46 shared library (G1438, G1416/G1436): the Liggett defect under linear weights, exact t-expansion.

  a(t)_i = (1 + t i) a_i, T(t) = a(t) ⋆ a(t), T = a ⋆ a, V = b ⋆ b (b_j = (j+1) a_(j+1)), n = k + 2:
    D(t) := (n+1) T(t)_(n+1)² − (n+2) T(t)_n T(t)_(n+2)
          = (1 + 2(n+1)t)·D0 + t²·(Z − P2) + t³·W3 + t⁴·DV,
      D0 = (n+1)T_(n+1)² − (n+2)T_nT_(n+2)                                    (Liggett defect of T)
      Z  = (n+1)³T_(n+1)² − n(n+2)²T_nT_(n+2)
      P2 = (n+2)(T_nV_n + T_(n+2)V_(n−2)) − 2(n+1)T_(n+1)V_(n−1)              (mixed defect, MixedLiggett*)
      W3 = 2(n+1)²T_(n+1)V_(n−1) − (n+2)(n·T_nV_n + (n+2)T_(n+2)V_(n−2))
      DV = (n+1)V_(n−1)² − (n+2)V_(n−2)V_n                                    (Liggett-type defect of V)
  (LinWeightConv.self_lin three times, then a ring identity.)  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LinWeightConv

namespace LibLigPerturb
open DetChain LibRing LibNewton LibLinWeightConv

variable {R : Type} (K : CRing R)

/-- Weighted sequence a(t)_i = (1 + t i) a_i. -/
def wa (t : R) (a : Nat → R) : Nat → R := fun i => K.mul (lw K t (castN K i)) (a i)
/-- b_j = (j+1) a_(j+1). -/
def db (a : Nat → R) : Nat → R := fun j => K.mul (castN K (j + 1)) (a (j + 1))

theorem defect_t (t : R) (a : Nat → R) (k : Nat) :
    K.add (K.mul (castN K (k + 3)) (K.mul (cv K (wa K t a) (wa K t a) (k + 3)) (cv K (wa K t a) (wa K t a) (k + 3))))
      (K.neg (K.mul (castN K (k + 4)) (K.mul (cv K (wa K t a) (wa K t a) (k + 2)) (cv K (wa K t a) (wa K t a) (k + 4)))))
    = K.add (K.mul (K.add K.one (K.mul (K.add (castN K (k + 3)) (castN K (k + 3))) t))
          (K.add (K.mul (castN K (k + 3)) (K.mul (cv K a a (k + 3)) (cv K a a (k + 3))))
            (K.neg (K.mul (castN K (k + 4)) (K.mul (cv K a a (k + 2)) (cv K a a (k + 4)))))))
      (K.add (K.mul (K.mul t t)
          (K.add (K.add (K.mul (K.mul (castN K (k + 3)) (K.mul (castN K (k + 3)) (castN K (k + 3)))) (K.mul (cv K a a (k + 3)) (cv K a a (k + 3))))
              (K.neg (K.mul (K.mul (castN K (k + 2)) (K.mul (castN K (k + 4)) (castN K (k + 4)))) (K.mul (cv K a a (k + 2)) (cv K a a (k + 4))))))
            (K.neg (K.add (K.mul (castN K (k + 4)) (K.add (K.mul (cv K a a (k + 2)) (cv K (db K a) (db K a) (k + 2)))
                  (K.mul (cv K a a (k + 4)) (cv K (db K a) (db K a) k))))
                (K.neg (K.mul (K.add (castN K (k + 3)) (castN K (k + 3))) (K.mul (cv K a a (k + 3)) (cv K (db K a) (db K a) (k + 1)))))))))
        (K.add (K.mul (K.mul t (K.mul t t))
            (K.add (K.mul (K.add (K.mul (castN K (k + 3)) (castN K (k + 3))) (K.mul (castN K (k + 3)) (castN K (k + 3))))
                (K.mul (cv K a a (k + 3)) (cv K (db K a) (db K a) (k + 1))))
              (K.neg (K.mul (castN K (k + 4)) (K.add (K.mul (castN K (k + 2)) (K.mul (cv K a a (k + 2)) (cv K (db K a) (db K a) (k + 2))))
                  (K.mul (castN K (k + 4)) (K.mul (cv K a a (k + 4)) (cv K (db K a) (db K a) k))))))))
          (K.mul (K.mul (K.mul t t) (K.mul t t))
            (K.add (K.mul (castN K (k + 3)) (K.mul (cv K (db K a) (db K a) (k + 1)) (cv K (db K a) (db K a) (k + 1))))
              (K.neg (K.mul (castN K (k + 4)) (K.mul (cv K (db K a) (db K a) k) (cv K (db K a) (db K a) (k + 2))))))))) := by
  have h2 : cv K (wa K t a) (wa K t a) (k + 2)
      = K.add (K.mul (lw K t (castN K (k + 2))) (cv K a a (k + 2))) (K.mul (K.mul t t) (cv K (db K a) (db K a) k)) :=
    self_lin K t a k
  have h3 : cv K (wa K t a) (wa K t a) (k + 3)
      = K.add (K.mul (lw K t (castN K (k + 3))) (cv K a a (k + 3))) (K.mul (K.mul t t) (cv K (db K a) (db K a) (k + 1))) :=
    self_lin K t a (k + 1)
  have h4 : cv K (wa K t a) (wa K t a) (k + 4)
      = K.add (K.mul (lw K t (castN K (k + 4))) (cv K a a (k + 4))) (K.mul (K.mul t t) (cv K (db K a) (db K a) (k + 2))) :=
    self_lin K t a (k + 2)
  rw [h2, h3, h4]
  have e3 : castN K (k + 3) = K.add K.one (castN K (k + 2)) := rfl
  have e4 : castN K (k + 4) = K.add K.one (K.add K.one (castN K (k + 2))) := rfl
  unfold lw
  rw [e3, e4]
  generalize castN K (k + 2) = c
  generalize cv K a a (k + 2) = T0
  generalize cv K a a (k + 3) = T1
  generalize cv K a a (k + 4) = T2
  generalize cv K (db K a) (db K a) k = V0
  generalize cv K (db K a) (db K a) (k + 1) = V1
  generalize cv K (db K a) (db K a) (k + 2) = V2
  lib_ring

end LibLigPerturb

#print axioms LibLigPerturb.defect_t
