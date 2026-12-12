/-
  ns/CNResid.lean — T37 goal NS-CN1 (approximate Crank–Nicolson runs exist), first piece: the exact energy identity
  of a CN step with a residual. Per mode r and component c (s = a′ + a, the doubled midpoint):
      a′_c − a_c = h(−ν w_r s_c + F_c) + e_c                                   (StepE)
    sq_diff   x′x′ = x x + (x′ − x)(x′ + x)
    mode_e    w|a′|² + hν w²|s|² = w|a|² + h w (s · F) + w (s · e)
    cn_sum_e  the sum over the modes
    cn_le_e   Σ w|a′|² ≤ Σ w|a|² + Σ w (s · e) once Σ w (s · F) = 0
    young3    2c (s · e) ≤ c²|s|² + |e|²   (to make the residual pairing small)
  With the neutrality Σ w (s · F) = 0 of the nonlinear term, the energy changes only by the residual pairing
  Σ w (s · e): this is what lets an approximate zero of the midpoint equation (residual e) keep the energy bound.
  Lean 4 core plus ns/PlanarCN, lib/RingTac. Proofs by hand.
-/
import ns.PlanarCN

namespace CNResid
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Galerkin2D Embed2D GalerkinForce Planar3D
  LerayProj LerayProj2 PlanarCN

section Ring
variable {R : Type} (K : CRing R) {I : Type}

/-- One Crank–Nicolson step with residual e on one mode, componentwise. -/
def StepE (h ν w : R) (a' a F e : V3 R) : Prop :=
  K.add a'.x (K.neg a.x) = K.add (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.x a.x)))) F.x)) e.x ∧
  K.add a'.y (K.neg a.y) = K.add (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.y a.y)))) F.y)) e.y ∧
  K.add a'.z (K.neg a.z) = K.add (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.z a.z)))) F.z)) e.z

theorem sq_diff (x x' : R) : K.mul x' x' = K.add (K.mul x x) (K.mul (K.add x' (K.neg x)) (K.add x' x)) := by
  lib_ring

theorem mode_e (h ν w : R) (a' a F e : V3 R) (st : StepE K h ν w a' a F e) :
    K.add (K.mul w (dot3 K a' a')) (K.mul (K.mul h ν) (K.mul w (K.mul w (dot3 K (add3 K a' a) (add3 K a' a)))))
      = K.add (K.add (K.mul w (dot3 K a a)) (K.mul h (K.mul w (dot3 K (add3 K a' a) F))))
          (K.mul w (dot3 K (add3 K a' a) e)) := by
  have px := sq_diff K a.x a'.x
  have py := sq_diff K a.y a'.y
  have pz := sq_diff K a.z a'.z
  show K.add (K.mul w (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z)))
      (K.mul (K.mul h ν) (K.mul w (K.mul w (K.add (K.add (K.mul (K.add a'.x a.x) (K.add a'.x a.x))
        (K.mul (K.add a'.y a.y) (K.add a'.y a.y))) (K.mul (K.add a'.z a.z) (K.add a'.z a.z))))))
    = K.add (K.add (K.mul w (K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z)))
      (K.mul h (K.mul w (K.add (K.add (K.mul (K.add a'.x a.x) F.x) (K.mul (K.add a'.y a.y) F.y))
        (K.mul (K.add a'.z a.z) F.z)))))
      (K.mul w (K.add (K.add (K.mul (K.add a'.x a.x) e.x) (K.mul (K.add a'.y a.y) e.y))
        (K.mul (K.add a'.z a.z) e.z)))
  rw [px, py, pz, st.1, st.2.1, st.2.2]
  generalize K.add a'.x a.x = sx
  generalize K.add a'.y a.y = sy
  generalize K.add a'.z a.z = sz
  generalize a.x = x
  generalize a.y = y
  generalize a.z = z
  generalize F.x = fx
  generalize F.y = fy
  generalize F.z = fz
  generalize e.x = ex
  generalize e.y = ey
  generalize e.z = ez
  lib_ring

/-- **Energy identity of an approximate CN step**, summed over the modes. -/
theorem cn_sum_e (w : I → R) (h ν : R) (a a' F e : I → V3 R)
    (st : ∀ r, StepE K h ν (w r) (a' r) (a r) (F r) (e r)) :
    ∀ l : List I,
    K.add (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l)
      (K.mul (K.mul h ν) (lsum K (fun r => K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l))
    = K.add (K.add (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l)
      (K.mul h (lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r))) l)))
      (lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (e r))) l)
  | [] => by
    show K.add K.zero (K.mul (K.mul h ν) K.zero) = K.add (K.add K.zero (K.mul h K.zero)) K.zero
    lib_ring
  | r :: l => by
    have ih := cn_sum_e w h ν a a' F e st l
    have m := mode_e K h ν (w r) (a' r) (a r) (F r) (e r) (st r)
    show K.add (K.add (K.mul (w r) (dot3 K (a' r) (a' r))) (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l))
        (K.mul (K.mul h ν) (K.add (K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r)))))
          (lsum K (fun r => K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l)))
      = K.add (K.add (K.add (K.mul (w r) (dot3 K (a r) (a r))) (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l))
        (K.mul h (K.add (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r)))
          (lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r))) l))))
        (K.add (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (e r)))
          (lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (e r))) l))
    revert ih m
    generalize lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l = L1
    generalize lsum K (fun r => K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l = LY
    generalize lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l = L0
    generalize lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r))) l = LP
    generalize lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (e r))) l = LE
    generalize K.mul (w r) (dot3 K (a' r) (a' r)) = X1
    generalize K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r)))) = Y
    generalize K.mul (w r) (dot3 K (a r) (a r)) = X0
    generalize K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r)) = Pp
    generalize K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (e r)) = Pe
    intro ih m
    have e1 : K.add (K.add X1 L1) (K.mul (K.mul h ν) (K.add Y LY))
        = K.add (K.add X1 (K.mul (K.mul h ν) Y)) (K.add L1 (K.mul (K.mul h ν) LY)) := by lib_ring
    have e2 : K.add (K.add (K.add X0 (K.mul h Pp)) Pe) (K.add (K.add L0 (K.mul h LP)) LE)
        = K.add (K.add (K.add X0 L0) (K.mul h (K.add Pp LP))) (K.add Pe LE) := by lib_ring
    rw [e1, m, ih, e2]

/-- **An approximate CN step raises the weighted energy at most by the residual pairing**, once the nonlinear term
  is neutral: Σ w|a′|² ≤ Σ w|a|² + Σ w (s · e). -/
theorem cn_le_e (P : Cone K) (w : I → R) (h ν : R) (a a' F e : I → V3 R) (l : List I)
    (hw : ∀ r, P.nn (w r)) (hh : P.nn h) (hν : P.nn ν)
    (st : ∀ r, StepE K h ν (w r) (a' r) (a r) (F r) (e r))
    (neutral : lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r))) l = K.zero) :
    Le K P (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l)
      (K.add (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l)
        (lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (e r))) l)) :=
  ⟨_, P.nn_mul _ _ (P.nn_mul _ _ hh hν) (lnn K P _ (fun r => P.nn_mul _ _ (hw r) (P.nn_mul _ _ (hw r) (d3nn K P _))) l),
    (cn_sum_e K w h ν a a' F e st l).trans (by rw [neutral, mul_zero K, add_zero'])⟩

/-- c s − e, componentwise. -/
def cse (c : R) (s e : V3 R) : V3 R :=
  ⟨K.add (K.mul c s.x) (K.neg e.x), K.add (K.mul c s.y) (K.neg e.y), K.add (K.mul c s.z) (K.neg e.z)⟩

/-- **Young's inequality for the residual pairing**: 2c (s · e) ≤ c²|s|² + |e|², with gap |c s − e|². -/
theorem young3 (P : Cone K) (c : R) (s e : V3 R) :
    Le K P (K.mul (K.add c c) (dot3 K s e)) (K.add (K.mul (K.mul c c) (dot3 K s s)) (dot3 K e e)) :=
  ⟨dot3 K (cse K c s e) (cse K c s e), d3nn K P _, by
    show K.add (K.mul (K.add c c) (K.add (K.add (K.mul s.x e.x) (K.mul s.y e.y)) (K.mul s.z e.z)))
        (K.add (K.add (K.mul (K.add (K.mul c s.x) (K.neg e.x)) (K.add (K.mul c s.x) (K.neg e.x)))
          (K.mul (K.add (K.mul c s.y) (K.neg e.y)) (K.add (K.mul c s.y) (K.neg e.y))))
          (K.mul (K.add (K.mul c s.z) (K.neg e.z)) (K.add (K.mul c s.z) (K.neg e.z))))
      = K.add (K.mul (K.mul c c) (K.add (K.add (K.mul s.x s.x) (K.mul s.y s.y)) (K.mul s.z s.z)))
        (K.add (K.add (K.mul e.x e.x) (K.mul e.y e.y)) (K.mul e.z e.z))
    generalize s.x = sx
    generalize s.y = sy
    generalize s.z = sz
    generalize e.x = ex
    generalize e.y = ey
    generalize e.z = ez
    lib_ring⟩

end Ring
end CNResid

#print axioms CNResid.sq_diff
#print axioms CNResid.mode_e
#print axioms CNResid.cn_sum_e
#print axioms CNResid.cn_le_e
#print axioms CNResid.young3
