/-
  lib/SU2Weyl.lean — T46 shared library, cycle 568 (G269, G270): Weyl character formula, dimension, center.

  Any commutative ring, χ = SU2Char.chi:
    weyl         (α − β)·χ_n(α + β, αβ) = α^{n+1} − β^{n+1}
    chi_dim      χ_n(2, 1) = n + 1   (castN; value at the identity = dimension of the representation)
    chi_center   χ_n(−t, d) = (−1)ⁿ χ_n(t, d)   (sign at the center −I of SU(2))
  (two-step induction, lib_ring.)
  Lean 4 core only, no axioms.
-/
import lib.SU2Fusion

namespace LibSU2Weyl
open DetChain LibRing LibSU2Char

variable {R : Type} (K : CRing R)

/-- **(α − β)χ_n(α+β, αβ) = α^{n+1} − β^{n+1}.** -/
theorem weyl (α β : R) : ∀ n,
    K.mul (K.add α (K.neg β)) (chi K (K.add α β) (K.mul α β) n) = K.add (pw K α (n + 1)) (K.neg (pw K β (n + 1)))
    ∧ K.mul (K.add α (K.neg β)) (chi K (K.add α β) (K.mul α β) (n + 1)) = K.add (pw K α (n + 2)) (K.neg (pw K β (n + 2)))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.mul (K.add α (K.neg β)) K.one = K.add (K.mul K.one α) (K.neg (K.mul K.one β)); lib_ring
    · show K.mul (K.add α (K.neg β)) (K.add (K.mul (K.add α β) K.one) (K.neg (K.mul (K.mul α β) K.zero)))
        = K.add (K.mul (K.mul K.one α) α) (K.neg (K.mul (K.mul K.one β) β))
      lib_ring
  | n + 1 => by
    have ⟨h0, h1⟩ := weyl α β n
    refine ⟨h1, ?_⟩
    have r : chi K (K.add α β) (K.mul α β) (n + 2) = K.add (K.mul (K.add α β) (chi K (K.add α β) (K.mul α β) (n + 1)))
        (K.neg (K.mul (K.mul α β) (chi K (K.add α β) (K.mul α β) n))) := rfl
    show K.mul (K.add α (K.neg β)) (chi K (K.add α β) (K.mul α β) (n + 2)) = K.add (K.mul (pw K α (n + 2)) α) (K.neg (K.mul (pw K β (n + 2)) β))
    rw [r, show K.mul (K.add α (K.neg β)) (K.add (K.mul (K.add α β) (chi K (K.add α β) (K.mul α β) (n + 1)))
        (K.neg (K.mul (K.mul α β) (chi K (K.add α β) (K.mul α β) n))))
        = K.add (K.mul (K.add α β) (K.mul (K.add α (K.neg β)) (chi K (K.add α β) (K.mul α β) (n + 1))))
            (K.neg (K.mul (K.mul α β) (K.mul (K.add α (K.neg β)) (chi K (K.add α β) (K.mul α β) n)))) by
      generalize chi K (K.add α β) (K.mul α β) (n + 1) = a; generalize chi K (K.add α β) (K.mul α β) n = b; lib_ring, h0, h1]
    show K.add (K.mul (K.add α β) (K.add (K.mul (pw K α (n + 1)) α) (K.neg (K.mul (pw K β (n + 1)) β))))
        (K.neg (K.mul (K.mul α β) (K.add (pw K α (n + 1)) (K.neg (pw K β (n + 1))))))
      = K.add (K.mul (K.mul (pw K α (n + 1)) α) α) (K.neg (K.mul (K.mul (pw K β (n + 1)) β) β))
    generalize pw K α (n + 1) = A; generalize pw K β (n + 1) = B
    lib_ring

/-- **χ_n(2, 1) = n + 1.** -/
theorem chi_dim : ∀ n, chi K (K.add K.one K.one) K.one n = castN K (n + 1)
    ∧ chi K (K.add K.one K.one) K.one (n + 1) = castN K (n + 2)
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.one = K.add K.one K.zero; lib_ring
    · show K.add (K.mul (K.add K.one K.one) K.one) (K.neg (K.mul K.one K.zero)) = K.add K.one (K.add K.one K.zero); lib_ring
  | n + 1 => by
    have ⟨h0, h1⟩ := chi_dim n
    refine ⟨h1, ?_⟩
    have r : chi K (K.add K.one K.one) K.one (n + 2) = K.add (K.mul (K.add K.one K.one) (chi K (K.add K.one K.one) K.one (n + 1)))
        (K.neg (K.mul K.one (chi K (K.add K.one K.one) K.one n))) := rfl
    show chi K (K.add K.one K.one) K.one (n + 2) = K.add K.one (K.add K.one (castN K (n + 1)))
    rw [r, h0, h1]
    show K.add (K.mul (K.add K.one K.one) (K.add K.one (castN K (n + 1)))) (K.neg (K.mul K.one (castN K (n + 1)))) = _
    generalize castN K (n + 1) = c; lib_ring

/-- **χ_n(−t, d) = (−1)ⁿ χ_n(t, d).** -/
theorem chi_center (t d : R) : ∀ n, chi K (K.neg t) d n = K.mul (pw K (K.neg K.one) n) (chi K t d n)
    ∧ chi K (K.neg t) d (n + 1) = K.mul (pw K (K.neg K.one) (n + 1)) (chi K t d (n + 1))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.one = K.mul K.one K.one; lib_ring
    · show K.add (K.mul (K.neg t) K.one) (K.neg (K.mul d K.zero)) = K.mul (K.mul K.one (K.neg K.one)) (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))); lib_ring
  | n + 1 => by
    have ⟨h0, h1⟩ := chi_center t d n
    refine ⟨h1, ?_⟩
    have r : chi K (K.neg t) d (n + 2) = K.add (K.mul (K.neg t) (chi K (K.neg t) d (n + 1))) (K.neg (K.mul d (chi K (K.neg t) d n))) := rfl
    have r' : chi K t d (n + 2) = K.add (K.mul t (chi K t d (n + 1))) (K.neg (K.mul d (chi K t d n))) := rfl
    show chi K (K.neg t) d (n + 2) = K.mul (K.mul (K.mul (pw K (K.neg K.one) n) (K.neg K.one)) (K.neg K.one)) (chi K t d (n + 2))
    rw [r, h0, h1, r']
    show K.add (K.mul (K.neg t) (K.mul (K.mul (pw K (K.neg K.one) n) (K.neg K.one)) (chi K t d (n + 1)))) _ = _
    generalize pw K (K.neg K.one) n = p; generalize chi K t d (n + 1) = a; generalize chi K t d n = b
    lib_ring

#print axioms LibSU2Weyl.weyl
#print axioms LibSU2Weyl.chi_dim
#print axioms LibSU2Weyl.chi_center

end LibSU2Weyl
