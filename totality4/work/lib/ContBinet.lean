/-
  lib/ContBinet.lean — T46 shared library, cycle 425 (G94): Binet form of constant continuants.

  Any commutative ring, a_i = α + β, g_i = αβ (pointwise):
    cont_hS     K_n(a, g) = h_n(α, β)          (TridiagConst.hS)
    binet       (α − β) K_n = α^{n+1} − β^{n+1}  (HSGeom.hS_geom)
  (Writing α, β for the roots of x² − tx + d gives t = α + β, d = αβ; Fibonacci is t = 1, d = −1.)
  Lean 4 core only, no axioms.
-/
import lib.CircDetPow

namespace LibContBinet
open DetChain LibRing LibSum LibSemi LibContinuant LibTridiagConst

variable {R : Type} (K : CRing R) (α β : R)

theorem cont_hS : ∀ n (a g : Nat → R), (∀ i, a i = K.add α β) → (∀ i, g i = K.mul α β) →
    cont K a g n = hS K α β n ∧ cont K a g (n + 1) = hS K α β (n + 1)
  | 0, a, _, ha, _ => ⟨rfl, by
      show a 0 = K.add (pw K α 1) (K.mul β K.one); rw [ha]; show _ = K.add (K.mul K.one α) _; lib_ring⟩
  | n + 1, a, g, ha, hg => by
    have ⟨_, h1⟩ := cont_hS n a g ha hg
    refine ⟨h1, ?_⟩
    have s1 := (cont_hS n (fun i => a (i + 1)) (fun i => g (i + 1)) (fun i => ha (i + 1)) (fun i => hg (i + 1))).2
    have t0 := (cont_hS n (fun i => a (i + 2)) (fun i => g (i + 2)) (fun i => ha (i + 2)) (fun i => hg (i + 2))).1
    show K.add (K.mul (a 0) (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1)))
      (K.neg (K.mul (g 0) (cont K (fun i => a (i + 2)) (fun i => g (i + 2)) n))) = hS K α β (n + 2)
    rw [s1, t0, ha, hg, hS_rec]

/-- **(α − β) K_n = α^{n+1} − β^{n+1}.** -/
theorem binet (n : Nat) (a g : Nat → R) (ha : ∀ i, a i = K.add α β) (hg : ∀ i, g i = K.mul α β) :
    K.mul (K.add α (K.neg β)) (cont K a g n) = K.add (pw K α (n + 1)) (K.neg (pw K β (n + 1))) := by
  rw [(cont_hS K α β n a g ha hg).1]; exact LibHSGeom.hS_geom K α β n

end LibContBinet

#print axioms LibContBinet.cont_hS
#print axioms LibContBinet.binet
