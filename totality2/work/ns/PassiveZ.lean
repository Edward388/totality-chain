/-
  ns/PassiveZ.lean — T37 goal s6g route (2), 2½D piece: with wave vectors k_r = (k2_r, 0) (no z-dependence) the
  z-part θ = a_z of the projected Crank–Nicolson Fourier–Galerkin step is a passive scalar with an exact energy
  identity, for every divergence-free s = a' + a (no planar assumption on the horizontal part):
      Σ θ'² + hν Σ w (θ' + θ)² = Σ θ².
    zv          the z-part as a field (0, 0, s_z)
    z_mode      the per-mode identity θ'² + hνw(θ' + θ)² = θ² + h(θ' + θ)F_z
    z_force     F_z = (Nl(s, s))_z = (Nl(s, zv s))_z, and Σ s_z F_z = B(k, s, zv s, zv s) = 0
    passive_z   the statement

  Lean 4 core plus ns/PlanarInv (proj_z, tri-free), ns/GalerkinForce, lib/RingTac. Proofs by hand.
-/
import ns.PlanarInv

namespace PassiveZ
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Embed2D GalerkinForce LerayProj LerayProj2 PlanarCN
  PlanarInv

section Ring
variable {R : Type} (K : CRing R) {I : Type}

def zf (s : I → V3 R) (q : I) : V3 R := ⟨K.zero, K.zero, (s q).z⟩

theorem z_dot (s : I → V3 R) (N : V3 R) (r : I) : dot3 K (zf K s r) N = K.mul (s r).z N.z := by
  show K.add (K.add (K.mul K.zero N.x) (K.mul K.zero N.y)) (K.mul (s r).z N.z) = K.mul (s r).z N.z
  generalize N.x = x
  generalize N.y = y
  generalize N.z = z
  generalize (s r).z = c
  lib_ring

theorem z_sum (w : I → R) (h ν : R) (a a' F : I → V3 R) (st : ∀ r, StepV K h ν (w r) (a' r) (a r) (F r)) :
    ∀ l : List I,
    K.add (lsum K (fun r => K.mul (a' r).z (a' r).z) l)
      (K.mul (K.mul h ν) (lsum K (fun r => K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z))) l))
    = K.add (lsum K (fun r => K.mul (a r).z (a r).z) l)
      (K.mul h (lsum K (fun r => K.mul (K.add (a' r).z (a r).z) (F r).z) l))
  | [] => by
    show K.add K.zero (K.mul (K.mul h ν) K.zero) = K.add K.zero (K.mul h K.zero)
    lib_ring
  | r :: l => by
    have ih := z_sum w h ν a a' F st l
    have m := per_mode K (a r).z (a' r).z (w r) (F r).z h ν (st r).2.2
    show K.add (K.add (K.mul (a' r).z (a' r).z) (lsum K (fun r => K.mul (a' r).z (a' r).z) l))
        (K.mul (K.mul h ν) (K.add (K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z)))
          (lsum K (fun r => K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z))) l)))
      = K.add (K.add (K.mul (a r).z (a r).z) (lsum K (fun r => K.mul (a r).z (a r).z) l))
        (K.mul h (K.add (K.mul (K.add (a' r).z (a r).z) (F r).z)
          (lsum K (fun r => K.mul (K.add (a' r).z (a r).z) (F r).z) l)))
    rw [m]
    revert ih
    generalize lsum K (fun r => K.mul (a' r).z (a' r).z) l = L1
    generalize lsum K (fun r => K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z))) l = LY
    generalize lsum K (fun r => K.mul (a r).z (a r).z) l = L0
    generalize lsum K (fun r => K.mul (K.add (a' r).z (a r).z) (F r).z) l = LP
    intro ih
    have e1 : K.add (K.add (K.add (K.mul (a r).z (a r).z)
          (K.add (K.neg (K.mul h (K.mul ν (K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z))))))
            (K.mul h (K.mul (K.add (a' r).z (a r).z) (F r).z)))) L1)
          (K.mul (K.mul h ν) (K.add (K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z))) LY))
        = K.add (K.add (K.mul (a r).z (a r).z) (K.mul h (K.mul (K.add (a' r).z (a r).z) (F r).z)))
            (K.add L1 (K.mul (K.mul h ν) LY)) := by
      generalize K.mul (a r).z (a r).z = A
      generalize K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z)) = Y
      generalize K.mul (K.add (a' r).z (a r).z) (F r).z = Q
      lib_ring
    rw [e1, ih]
    generalize K.mul (a r).z (a r).z = A
    generalize K.mul (K.add (a' r).z (a r).z) (F r).z = Q
    lib_ring

/-- **Passive z-part**: exact energy identity of θ = a_z for the 3D CN step with k_z = 0. -/
theorem passive_z (l : List I) (k2 : I → V2 R) (κ' w : I → R) (δ : I → I → I → R) (ι h ν : R) (a a' : I → V3 R)
    (hdiv : ∀ p, dot3 K (add3 K (a' p) (a p)) (emb K (k2 p)) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨
      (δ p q r = K.one ∧ add3 K (emb K (k2 q)) (emb K (k2 r)) = neg3 K (emb K (k2 p))))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ r, StepV K h ν (w r) (a' r) (a r)
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) (fun p => add3 K (a' p) (a p))
        (fun p => add3 K (a' p) (a p)) r))) :
    K.add (lsum K (fun r => K.mul (a' r).z (a' r).z) l)
      (K.mul (K.mul h ν) (lsum K (fun r => K.mul (w r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z))) l))
    = lsum K (fun r => K.mul (a r).z (a r).z) l := by
  rw [z_sum K w h ν a a' _ st l]
  have e : ∀ r, K.mul (K.add (a' r).z (a r).z)
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) (fun p => add3 K (a' p) (a p))
        (fun p => add3 K (a' p) (a p)) r)).z
      = dot3 K (zf K (fun p => add3 K (a' p) (a p)) r)
          (Nl K l δ ι (fun p => emb K (k2 p)) (fun p => add3 K (a' p) (a p)) (zf K (fun p => add3 K (a' p) (a p))) r) :=
    fun r => by
      rw [proj_z, z_dot]
      try rfl
  have n := neutral K l δ ι (fun p => emb K (k2 p)) (fun p => add3 K (a' p) (a p))
    (zf K (fun p => add3 K (a' p) (a p))) hdiv htri hsym h2
  rw [lsum_ext K _ _ e l, ← B_eq K l δ ι (fun p => emb K (k2 p)) (fun p => add3 K (a' p) (a p))
    (zf K (fun p => add3 K (a' p) (a p))) (zf K (fun p => add3 K (a' p) (a p))), n, mul_zero K, add_zero']

end Ring
end PassiveZ

#print axioms PassiveZ.z_dot
#print axioms PassiveZ.z_sum
#print axioms PassiveZ.passive_z
