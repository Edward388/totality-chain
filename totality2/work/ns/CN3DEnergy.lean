/-
  ns/CN3DEnergy.lean — T37 goal s6g: the projected Crank–Nicolson step of the 3D Fourier–Galerkin scheme has an
  exact energy identity, for every datum and every truncation (no O(h²) remainder, unlike the implicit-viscosity
  step of EnergyStep):
      Σ|a'|² + hν Σ w|s|² = Σ|a|² + h Σ s·F,   s = a' + a,
  and with F_r = P_r Nl_r(s, s) and s divergence-free the force term vanishes, so Σ|a'|² ≤ Σ|a|².
    mode_e        the per-mode identity |a'|² + hν w|s|² = |a|² + h s·F
    e_sum         its sum over the mode list
    e_neutral     Σ s_r · P_r Nl_r(s, s) = 0 for divergence-free s (GalerkinForce.neutral_force, proj_test)
    cn3d_energy   the statement

  Lean 4 core plus ns/PlanarCN (StepV), ns/GalerkinForce, ns/LerayProj2, lib/RingTac. Proofs by hand.
-/
import ns.PlanarCN

namespace CN3DEnergy
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D GalerkinForce LerayProj LerayProj2 PlanarCN

section Ring
variable {R : Type} (K : CRing R) {I : Type}

theorem mode_e (h ν w : R) (a' a F : V3 R) (st : StepV K h ν w a' a F) :
    K.add (dot3 K a' a') (K.mul (K.mul h ν) (K.mul w (dot3 K (add3 K a' a) (add3 K a' a))))
      = K.add (dot3 K a a) (K.mul h (dot3 K (add3 K a' a) F)) := by
  have px := per_mode K a.x a'.x w F.x h ν st.1
  have py := per_mode K a.y a'.y w F.y h ν st.2.1
  have pz := per_mode K a.z a'.z w F.z h ν st.2.2
  show K.add (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z))
      (K.mul (K.mul h ν) (K.mul w (K.add (K.add (K.mul (K.add a'.x a.x) (K.add a'.x a.x))
        (K.mul (K.add a'.y a.y) (K.add a'.y a.y))) (K.mul (K.add a'.z a.z) (K.add a'.z a.z)))))
    = K.add (K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z))
      (K.mul h (K.add (K.add (K.mul (K.add a'.x a.x) F.x) (K.mul (K.add a'.y a.y) F.y))
        (K.mul (K.add a'.z a.z) F.z)))
  rw [px, py, pz]
  generalize K.add a'.x a.x = sx
  generalize K.add a'.y a.y = sy
  generalize K.add a'.z a.z = sz
  generalize a.x = x
  generalize a.y = y
  generalize a.z = z
  generalize F.x = fx
  generalize F.y = fy
  generalize F.z = fz
  lib_ring

theorem e_sum (w : I → R) (h ν : R) (a a' F : I → V3 R) (st : ∀ r, StepV K h ν (w r) (a' r) (a r) (F r)) :
    ∀ l : List I,
    K.add (lsum K (fun r => dot3 K (a' r) (a' r)) l)
      (K.mul (K.mul h ν) (lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r)))) l))
    = K.add (lsum K (fun r => dot3 K (a r) (a r)) l)
      (K.mul h (lsum K (fun r => dot3 K (add3 K (a' r) (a r)) (F r)) l))
  | [] => by
    show K.add K.zero (K.mul (K.mul h ν) K.zero) = K.add K.zero (K.mul h K.zero)
    lib_ring
  | r :: l => by
    have ih := e_sum w h ν a a' F st l
    have m := mode_e K h ν (w r) (a' r) (a r) (F r) (st r)
    show K.add (K.add (dot3 K (a' r) (a' r)) (lsum K (fun r => dot3 K (a' r) (a' r)) l))
        (K.mul (K.mul h ν) (K.add (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))
          (lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r)))) l)))
      = K.add (K.add (dot3 K (a r) (a r)) (lsum K (fun r => dot3 K (a r) (a r)) l))
        (K.mul h (K.add (dot3 K (add3 K (a' r) (a r)) (F r))
          (lsum K (fun r => dot3 K (add3 K (a' r) (a r)) (F r)) l)))
    revert ih m
    generalize lsum K (fun r => dot3 K (a' r) (a' r)) l = L1
    generalize lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r)))) l = LY
    generalize lsum K (fun r => dot3 K (a r) (a r)) l = L0
    generalize lsum K (fun r => dot3 K (add3 K (a' r) (a r)) (F r)) l = LP
    generalize dot3 K (a' r) (a' r) = X1
    generalize K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))) = Y
    generalize dot3 K (a r) (a r) = X0
    generalize dot3 K (add3 K (a' r) (a r)) (F r) = Pp
    intro ih m
    have e1 : K.add (K.add X1 L1) (K.mul (K.mul h ν) (K.add Y LY))
        = K.add (K.add X1 (K.mul (K.mul h ν) Y)) (K.add L1 (K.mul (K.mul h ν) LY)) := by lib_ring
    have e2 : K.add (K.add X0 (K.mul h Pp)) (K.add L0 (K.mul h LP))
        = K.add (K.add X0 L0) (K.mul h (K.add Pp LP)) := by lib_ring
    rw [e1, m, ih, e2]

theorem e_neutral (l : List I) (δ : I → I → I → R) (ι : R) (k s : I → V3 R) (κ : I → R)
    (hdiv : ∀ p, dot3 K (s p) (k p) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero) :
    lsum K (fun r => dot3 K (s r) (proj K (κ r) (k r) (Nl K l δ ι k s s r))) l = K.zero :=
  proj_neutral K l δ ι k s κ hdiv htri hsym h2

/-- **Exact CN energy for the 3D Galerkin scheme**: Σ|a'|² ≤ Σ|a|² for every datum, with the exact
dissipation hν Σ w|a' + a|². -/
theorem cn3d_energy (P : Cone K) (l : List I) (δ : I → I → I → R) (ι h ν : R) (k : I → V3 R) (κ w : I → R)
    (a a' : I → V3 R) (hw : ∀ r, P.nn (w r)) (hh : P.nn h) (hν : P.nn ν)
    (hdiv : ∀ p, dot3 K (add3 K (a' p) (a p)) (k p) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ r, StepV K h ν (w r) (a' r) (a r)
      (proj K (κ r) (k r) (Nl K l δ ι k (fun p => add3 K (a' p) (a p)) (fun p => add3 K (a' p) (a p)) r))) :
    Le K P (lsum K (fun r => dot3 K (a' r) (a' r)) l) (lsum K (fun r => dot3 K (a r) (a r)) l) :=
  ⟨_, P.nn_mul _ _ (P.nn_mul _ _ hh hν) (lnn K P _ (fun r => P.nn_mul _ _ (hw r) (d3nn K P _)) l),
    (e_sum K w h ν a a' _ st l).trans (by
      rw [e_neutral K l δ ι k (fun p => add3 K (a' p) (a p)) κ hdiv htri hsym h2, mul_zero K, add_zero'])⟩

end Ring
end CN3DEnergy

#print axioms CN3DEnergy.mode_e
#print axioms CN3DEnergy.e_sum
#print axioms CN3DEnergy.e_neutral
#print axioms CN3DEnergy.cn3d_energy
