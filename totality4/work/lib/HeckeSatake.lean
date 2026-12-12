/-
  lib/HeckeSatake.lean — T46 shared library (G1445, agent1 T51): Satake form of eigenvector coefficients at prime powers.

  sat α β r = Σ_{i=0}^{r} α^i β^(r−i)  (as the recursion sat (r+1) = β^(r+1) + α·sat r).
    sat_rec      sat (r+2) = (α+β)·sat (r+1) − αβ·sat r
    satake       a T_p-eigenvector (LibHeckeOp, eigenvalue λ = α+β, weight factor c = αβ) with a_1 = 1 has
                 a_(p^r) = sat α β r for every r      (p^r = LibHeckeEigen.pp p r)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeEigen

namespace LibHeckeSatake
open DetChain LibRing LibMod LibHeckeOp LibHeckeEigen

variable {R : Type} (K : CRing R)

def sat (α β : R) : Nat → R
  | 0 => K.one
  | r + 1 => K.add (pw K β (r + 1)) (K.mul α (sat α β r))

theorem sat_rec (α β : R) : ∀ r,
    sat K α β (r + 2) = K.add (K.mul (K.add α β) (sat K α β (r + 1))) (K.neg (K.mul (K.mul α β) (sat K α β r)))
  | 0 => by
    show K.add (pw K β 2) (K.mul α (K.add (pw K β 1) (K.mul α K.one)))
      = K.add (K.mul (K.add α β) (K.add (pw K β 1) (K.mul α K.one))) (K.neg (K.mul (K.mul α β) K.one))
    rw [show pw K β 2 = K.mul (K.mul K.one β) β from rfl, show pw K β 1 = K.mul K.one β from rfl]
    lib_ring
  | r + 1 => by
    have ih := sat_rec α β r
    show K.add (pw K β (r + 3)) (K.mul α (sat K α β (r + 2)))
      = K.add (K.mul (K.add α β) (K.add (pw K β (r + 2)) (K.mul α (sat K α β (r + 1)))))
          (K.neg (K.mul (K.mul α β) (K.add (pw K β (r + 1)) (K.mul α (sat K α β r)))))
    rw [ih]
    rw [show pw K β (r + 3) = K.mul (K.mul (pw K β (r + 1)) β) β from rfl, show pw K β (r + 2) = K.mul (pw K β (r + 1)) β from rfl]
    generalize pw K β (r + 1) = P
    lib_ring

theorem satake {p : Nat} (hp1 : 1 < p) (α β : R) (a : Nat → R)
    (heig : ∀ n, hk K p (K.mul α β) a n = K.mul (K.add α β) (a n)) (h1 : a 1 = K.one) :
    ∀ r, a (pp p r) = sat K α β r ∧ a (pp p (r + 1)) = sat K α β (r + 1)
  | 0 => by
    refine ⟨h1, ?_⟩
    rw [show pp p 1 = p * 1 from rfl, show p * 1 = p by lib_nat, eig_one K hp1 _ _ a heig h1]
    show K.add α β = K.add (K.mul K.one β) (K.mul α K.one)
    lib_ring
  | r + 1 => by
    have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp1
    obtain ⟨ih0, ih1⟩ := satake hp1 α β a heig h1 r
    refine ⟨ih1, ?_⟩
    rw [eig_pow K hp0 _ _ a heig r, ih0, ih1, sat_rec K α β r]

end LibHeckeSatake

#print axioms LibHeckeSatake.sat_rec
#print axioms LibHeckeSatake.satake
