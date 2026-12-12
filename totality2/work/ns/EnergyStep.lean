/-
  ns/EnergyStep.lean — T37 cycle 1201 (goal G773): the discrete energy inequality of the implicit-viscosity scheme,
  over any commutative ring with a nonnegative cone (h, ν, w ≥ 0). With E = Σ|a|², Z = Σ w|a|² and a force that is
  energy-neutral at the old state, Σ_r a_r·N_r = 0 (GalerkinForce.proj_neutral):
    comp_energy   a'² + 2x·a'² ≤ a² + 2h·n·a'                        ((1+x)a' = a + hn, x = hνw)
    energy_step   E(a') + 2hν·Z(a') ≤ E(a) + 3h²·Σ|N|² + 2h²ν²·Σ w²|a|²
  (dot the step with a', ⟨a, a'⟩ ≤ (|a|² + |a'|²)/2, neutrality moves the force onto a' − a, Young and TimeLip).
  Summed over n steps of size h the error is O(h): the energy inequality E(t) + 2ν∫Z ≤ E(0) holds in the limit.

  Lean 4 core plus ns/TimeLip, ns/EnstDiff (sub3), ns/ForceBound (lsum_le), lib/RingTac.
-/
import ns.TimeLip

namespace EnergyStep
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ForceBound EnstStep EnstDiff TimeLip

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem comp_energy (h ν w a' a n : R) (hs : StepC K h ν w a' a n) :
    Le K P (K.add (K.mul a' a') (K.mul (K.add (K.mul (K.mul h ν) w) (K.mul (K.mul h ν) w)) (K.mul a' a')))
      (K.add (K.mul a a) (K.mul (K.add h h) (K.mul n a'))) := by
  unfold StepC at hs
  refine ⟨K.mul (K.add a (K.neg a')) (K.add a (K.neg a')), P.nn_sq _, ?_⟩
  -- 2(1+x)a'² = 2a a' + 2h n a'
  have e : K.mul (K.add K.one (K.mul (K.mul h ν) w)) (K.mul a' a') = K.add (K.mul a a') (K.mul h (K.mul n a')) := by
    calc _ = K.mul (K.mul (K.add K.one (K.mul (K.mul h ν) w)) a') a' := by lib_ring
      _ = K.mul (K.add a (K.mul h n)) a' := by rw [hs]
      _ = _ := by lib_ring
  generalize K.mul (K.mul h ν) w = x at e ⊢
  calc K.add (K.add (K.mul a' a') (K.mul (K.add x x) (K.mul a' a'))) (K.mul (K.add a (K.neg a')) (K.add a (K.neg a')))
      = K.add (K.add (K.mul a a) (K.neg (K.add (K.mul a a') (K.mul a a'))))
          (K.add (K.mul (K.add K.one x) (K.mul a' a')) (K.mul (K.add K.one x) (K.mul a' a'))) := by lib_ring
    _ = K.add (K.add (K.mul a a) (K.neg (K.add (K.mul a a') (K.mul a a'))))
          (K.add (K.add (K.mul a a') (K.mul h (K.mul n a'))) (K.add (K.mul a a') (K.mul h (K.mul n a')))) := by rw [e]
    _ = _ := by lib_ring

theorem mode_energy (h ν w : R) (a' a N : V3 R) (hs : Step K h ν w a' a N) :
    Le K P (K.add (dot3 K a' a') (K.mul (K.add (K.mul (K.mul h ν) w) (K.mul (K.mul h ν) w)) (dot3 K a' a')))
      (K.add (dot3 K a a) (K.mul (K.add h h) (dot3 K N a'))) := by
  have cx := comp_energy K P h ν w a'.x a.x N.x hs.1
  have cy := comp_energy K P h ν w a'.y a.y N.y hs.2.1
  have cz := comp_energy K P h ν w a'.z a.z N.z hs.2.2
  have s := le_add' K P _ _ _ _ (le_add' K P _ _ _ _ cx cy) cz
  refine le_trans' K P _ _ _ ⟨K.zero, P.nn_zero, ?_⟩ (le_trans' K P _ _ _ s ⟨K.zero, P.nn_zero, ?_⟩)
  · show K.add (K.add (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z))
        (K.mul (K.add (K.mul (K.mul h ν) w) (K.mul (K.mul h ν) w)) (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z)))) K.zero = _
    lib_ring
  · show _ = K.add (K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z))
      (K.mul (K.add h h) (K.add (K.add (K.mul N.x a'.x) (K.mul N.y a'.y)) (K.mul N.z a'.z)))
    lib_ring

/-- Young per mode: 2h⟨N, d⟩ ≤ h²|N|² + |d|² -/
theorem young3 (h : R) (N d : V3 R) :
    Le K P (K.mul (K.add h h) (dot3 K N d)) (K.add (K.mul (K.mul h h) (dot3 K N N)) (dot3 K d d)) := by
  refine ⟨K.add (K.add (K.mul (K.add (K.mul h N.x) (K.neg d.x)) (K.add (K.mul h N.x) (K.neg d.x)))
      (K.mul (K.add (K.mul h N.y) (K.neg d.y)) (K.add (K.mul h N.y) (K.neg d.y))))
      (K.mul (K.add (K.mul h N.z) (K.neg d.z)) (K.add (K.mul h N.z) (K.neg d.z))),
    P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (P.nn_sq _), ?_⟩
  show K.add (K.mul (K.add h h) (K.add (K.add (K.mul N.x d.x) (K.mul N.y d.y)) (K.mul N.z d.z))) _
    = K.add (K.mul (K.mul h h) (K.add (K.add (K.mul N.x N.x) (K.mul N.y N.y)) (K.mul N.z N.z)))
      (K.add (K.add (K.mul d.x d.x) (K.mul d.y d.y)) (K.mul d.z d.z))
  lib_ring

theorem energy_step (l : List I) (h ν : R) (hh : P.nn h) (hν : P.nn ν) (w : I → R) (hw : ∀ r, P.nn (w r))
    (a' a N : I → V3 R) (hs : ∀ r, Step K h ν (w r) (a' r) (a r) (N r))
    (hneut : lsum K (fun r => dot3 K (N r) (a r)) l = K.zero) :
    Le K P (K.add (lsum K (fun r => dot3 K (a' r) (a' r)) l) (K.mul (K.add (K.mul h ν) (K.mul h ν)) (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l)))
      (K.add (lsum K (fun r => dot3 K (a r) (a r)) l)
        (K.add (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul h h)) (lsum K (fun r => dot3 K (N r) (N r)) l))
          (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h h) (K.mul ν ν))) (lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (a r) (a r))) l)))) := by
  -- per-mode energy, summed
  have t := lsum_le K P _ _ (fun r => mode_energy K P h ν (w r) (a' r) (a r) (N r) (hs r)) l
  -- Σ⟨N, a'⟩ = Σ⟨N, a' − a⟩ by neutrality, then Young
  have y := lsum_le K P _ _ (fun r => young3 K P h (N r) (sub3 K (a' r) (a r))) l
  have tl := time_lip K P l h ν hh hν w hw a' a N hs
  have eN : lsum K (fun r => K.mul (K.add h h) (dot3 K (N r) (a' r))) l
      = K.add (lsum K (fun r => K.mul (K.add h h) (dot3 K (N r) (sub3 K (a' r) (a r)))) l)
          (K.mul (K.add h h) (lsum K (fun r => dot3 K (N r) (a r)) l)) := by
    rw [← lsum_mul_left, ← lsum_add]
    refine lsum_ext K _ _ (fun r => ?_) l
    show K.mul (K.add h h) (K.add (K.add (K.mul (N r).x (a' r).x) (K.mul (N r).y (a' r).y)) (K.mul (N r).z (a' r).z))
      = K.add (K.mul (K.add h h) (K.add (K.add (K.mul (N r).x (K.add (a' r).x (K.neg (a r).x))) (K.mul (N r).y (K.add (a' r).y (K.neg (a r).y))))
          (K.mul (N r).z (K.add (a' r).z (K.neg (a r).z)))))
        (K.mul (K.add h h) (K.add (K.add (K.mul (N r).x (a r).x) (K.mul (N r).y (a r).y)) (K.mul (N r).z (a r).z)))
    lib_ring
  rw [hneut] at eN
  have L1 : lsum K (fun r => K.add (dot3 K (a' r) (a' r)) (K.mul (K.add (K.mul (K.mul h ν) (w r)) (K.mul (K.mul h ν) (w r))) (dot3 K (a' r) (a' r)))) l
      = K.add (lsum K (fun r => dot3 K (a' r) (a' r)) l) (K.mul (K.add (K.mul h ν) (K.mul h ν)) (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l)) := by
    rw [← lsum_mul_left, ← lsum_add]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  have R1 : lsum K (fun r => K.add (dot3 K (a r) (a r)) (K.mul (K.add h h) (dot3 K (N r) (a' r)))) l
      = K.add (lsum K (fun r => dot3 K (a r) (a r)) l) (lsum K (fun r => K.mul (K.add h h) (dot3 K (N r) (a' r))) l) := by
    rw [lsum_add]
  rw [L1, R1, eN] at t
  have Y1 : lsum K (fun r => K.add (K.mul (K.mul h h) (dot3 K (N r) (N r))) (dot3 K (sub3 K (a' r) (a r)) (sub3 K (a' r) (a r)))) l
      = K.add (K.mul (K.mul h h) (lsum K (fun r => dot3 K (N r) (N r)) l)) (lsum K (fun r => dot3 K (sub3 K (a' r) (a r)) (sub3 K (a' r) (a r))) l) := by
    rw [← lsum_mul_left, lsum_add]
  rw [Y1] at y
  have two : P.nn (K.add K.one K.one) := P.nn_add _ _ (RatModel.nn_one' K P) (RatModel.nn_one' K P)
  have c1 := le_trans' K P _ _ _ y (le_add' K P _ _ _ _ (le_refl' K P _) tl)
  have c2 := le_add' K P _ _ _ _ (le_refl' K P (lsum K (fun r => dot3 K (a r) (a r)) l))
    (le_add' K P _ _ _ _ c1 (le_refl' K P (K.mul (K.add h h) K.zero)))
  refine le_trans' K P _ _ _ t (le_trans' K P _ _ _ c2 ⟨K.zero, P.nn_zero, ?_⟩)
  generalize lsum K (fun r => dot3 K (a r) (a r)) l = E
  generalize lsum K (fun r => dot3 K (N r) (N r)) l = G
  generalize lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (a r) (a r))) l = A
  lib_ring

end Gen

end EnergyStep
#print axioms EnergyStep.comp_energy
#print axioms EnergyStep.mode_energy
#print axioms EnergyStep.young3
#print axioms EnergyStep.energy_step
