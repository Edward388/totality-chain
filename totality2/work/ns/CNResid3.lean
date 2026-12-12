/-
  ns/CNResid3.lean — T37 goal NS-CN1 (piece -b, assembled): the energy bound of one approximate Crank–Nicolson
  step over a list of modes. With weights w ≥ 0, h, ν, c ≥ 0, a residual e and a neutral nonlinear term
  (Σ w (s · F) = 0, s = a′ + a), writing E = Σ w|a|², E′ = Σ w|a′|², Q = Σ w|e|²:
      2c·E′ ≤ 2c·E + c²(2E′ + 2E) + Q                                               (cn_energy_step)
  from ns/CNResid (cn_le_e, young3) and ns/CNResid2 (energy_tot, par_le) summed over the modes.
    le_add2, le_mul_l, lsum_mono, lsum_ext, lsum_scale, lsum_add2, young_sum, par_sum, cn_energy_step
  Lean 4 core plus ns/CNResid2. Proofs by hand.
-/
import ns.CNResid2

namespace CNResid3
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Galerkin2D Embed2D GalerkinForce Planar3D
  LerayProj LerayProj2 PlanarCN CNResid CNResid2

section Ring
variable {R : Type} (K : CRing R) {I : Type}

theorem le_add2 (P : Cone K) (a b c d : R) (h1 : Le K P a b) (h2 : Le K P c d) :
    Le K P (K.add a c) (K.add b d) := by
  obtain ⟨d1, n1, e1⟩ := h1
  obtain ⟨d2, n2, e2⟩ := h2
  refine ⟨K.add d1 d2, P.nn_add _ _ n1 n2, ?_⟩
  rw [← e1, ← e2]
  lib_ring

theorem le_mul_l (P : Cone K) (w x y : R) (hw : P.nn w) (h : Le K P x y) : Le K P (K.mul w x) (K.mul w y) := by
  obtain ⟨d, n, e⟩ := h
  refine ⟨K.mul w d, P.nn_mul _ _ hw n, ?_⟩
  rw [← e]
  lib_ring

theorem lsum_mono (P : Cone K) (f g : I → R) (h : ∀ r, Le K P (f r) (g r)) :
    ∀ l : List I, Le K P (lsum K f l) (lsum K g l)
  | [] => le_refl' K P K.zero
  | r :: l => le_add2 K P _ _ _ _ (h r) (lsum_mono P f g h l)

theorem lsum_ext (f g : I → R) (h : ∀ r, f r = g r) : ∀ l : List I, lsum K f l = lsum K g l
  | [] => rfl
  | r :: l => by
    show K.add (f r) (lsum K f l) = K.add (g r) (lsum K g l)
    rw [h r, lsum_ext f g h l]

theorem lsum_scale (c : R) (f : I → R) : ∀ l : List I, lsum K (fun r => K.mul c (f r)) l = K.mul c (lsum K f l)
  | [] => by
    show K.zero = K.mul c K.zero
    lib_ring
  | r :: l => by
    show K.add (K.mul c (f r)) (lsum K (fun r => K.mul c (f r)) l) = K.mul c (K.add (f r) (lsum K f l))
    rw [lsum_scale c f l]
    generalize f r = x
    generalize lsum K f l = y
    lib_ring

theorem lsum_add2 (f g : I → R) :
    ∀ l : List I, lsum K (fun r => K.add (f r) (g r)) l = K.add (lsum K f l) (lsum K g l)
  | [] => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | r :: l => by
    show K.add (K.add (f r) (g r)) (lsum K (fun r => K.add (f r) (g r)) l)
      = K.add (K.add (f r) (lsum K f l)) (K.add (g r) (lsum K g l))
    rw [lsum_add2 f g l]
    generalize f r = x
    generalize g r = y
    generalize lsum K f l = u
    generalize lsum K g l = v
    lib_ring

/-- Young summed: 2c·Σ w (s · e) ≤ c²·Σ w|s|² + Σ w|e|². -/
theorem young_sum (P : Cone K) (c : R) (w : I → R) (s e : I → V3 R) (hw : ∀ r, P.nn (w r)) (l : List I) :
    Le K P (K.mul (K.add c c) (lsum K (fun r => K.mul (w r) (dot3 K (s r) (e r))) l))
      (K.add (K.mul (K.mul c c) (lsum K (fun r => K.mul (w r) (dot3 K (s r) (s r))) l))
        (lsum K (fun r => K.mul (w r) (dot3 K (e r) (e r))) l)) := by
  have m := lsum_mono K P _ _ (fun r => le_mul_l K P (w r) _ _ (hw r) (young3 K P c (s r) (e r))) l
  have e1 : lsum K (fun r => K.mul (w r) (K.mul (K.add c c) (dot3 K (s r) (e r)))) l
      = K.mul (K.add c c) (lsum K (fun r => K.mul (w r) (dot3 K (s r) (e r))) l) := by
    rw [← lsum_scale K (K.add c c) (fun r => K.mul (w r) (dot3 K (s r) (e r))) l]
    exact lsum_ext K _ _ (fun r => by
      show K.mul (w r) (K.mul (K.add c c) (dot3 K (s r) (e r))) = K.mul (K.add c c) (K.mul (w r) (dot3 K (s r) (e r)))
      generalize w r = W
      generalize dot3 K (s r) (e r) = D
      lib_ring) l
  have e2 : lsum K (fun r => K.mul (w r) (K.add (K.mul (K.mul c c) (dot3 K (s r) (s r))) (dot3 K (e r) (e r)))) l
      = K.add (K.mul (K.mul c c) (lsum K (fun r => K.mul (w r) (dot3 K (s r) (s r))) l))
        (lsum K (fun r => K.mul (w r) (dot3 K (e r) (e r))) l) := by
    rw [← lsum_scale K (K.mul c c) (fun r => K.mul (w r) (dot3 K (s r) (s r))) l,
      ← lsum_add2 K (fun r => K.mul (K.mul c c) (K.mul (w r) (dot3 K (s r) (s r))))
        (fun r => K.mul (w r) (dot3 K (e r) (e r))) l]
    exact lsum_ext K _ _ (fun r => by
      show K.mul (w r) (K.add (K.mul (K.mul c c) (dot3 K (s r) (s r))) (dot3 K (e r) (e r)))
        = K.add (K.mul (K.mul c c) (K.mul (w r) (dot3 K (s r) (s r)))) (K.mul (w r) (dot3 K (e r) (e r)))
      generalize w r = W
      generalize dot3 K (s r) (s r) = D
      generalize dot3 K (e r) (e r) = D'
      lib_ring) l
  rw [e1, e2] at m
  exact m

/-- Parallelogram summed: Σ w|a′ + a|² ≤ 2Σ w|a′|² + 2Σ w|a|². -/
theorem par_sum (P : Cone K) (w : I → R) (a a' : I → V3 R) (hw : ∀ r, P.nn (w r)) (l : List I) :
    Le K P (lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r)))) l)
      (K.add (K.add (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l)
          (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l))
        (K.add (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l)
          (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l))) := by
  have m := lsum_mono K P _ _ (fun r => le_mul_l K P (w r) _ _ (hw r) (par_le K P (a' r) (a r))) l
  have e2 : lsum K (fun r => K.mul (w r) (K.add (K.add (dot3 K (a' r) (a' r)) (dot3 K (a' r) (a' r)))
        (K.add (dot3 K (a r) (a r)) (dot3 K (a r) (a r))))) l
      = K.add (K.add (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l)
          (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l))
        (K.add (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l)
          (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l)) := by
    rw [← lsum_add2 K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l,
      ← lsum_add2 K (fun r => K.mul (w r) (dot3 K (a r) (a r))) (fun r => K.mul (w r) (dot3 K (a r) (a r))) l,
      ← lsum_add2 K (fun r => K.add (K.mul (w r) (dot3 K (a' r) (a' r))) (K.mul (w r) (dot3 K (a' r) (a' r))))
        (fun r => K.add (K.mul (w r) (dot3 K (a r) (a r))) (K.mul (w r) (dot3 K (a r) (a r)))) l]
    exact lsum_ext K _ _ (fun r => by
      show K.mul (w r) (K.add (K.add (dot3 K (a' r) (a' r)) (dot3 K (a' r) (a' r)))
          (K.add (dot3 K (a r) (a r)) (dot3 K (a r) (a r))))
        = K.add (K.add (K.mul (w r) (dot3 K (a' r) (a' r))) (K.mul (w r) (dot3 K (a' r) (a' r))))
          (K.add (K.mul (w r) (dot3 K (a r) (a r))) (K.mul (w r) (dot3 K (a r) (a r))))
      generalize w r = W
      generalize dot3 K (a' r) (a' r) = D
      generalize dot3 K (a r) (a r) = D'
      lib_ring) l
  rw [e2] at m
  exact m

/-- **Energy bound of one approximate CN step**:
  2c·Σ w|a′|² ≤ 2c·Σ w|a|² + c²(2Σ w|a′|² + 2Σ w|a|²) + Σ w|e|². -/
theorem cn_energy_step (P : Cone K) (w : I → R) (h ν c : R) (a a' F e : I → V3 R) (l : List I)
    (hw : ∀ r, P.nn (w r)) (hh : P.nn h) (hν : P.nn ν) (hc : P.nn c)
    (st : ∀ r, StepE K h ν (w r) (a' r) (a r) (F r) (e r))
    (neutral : lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r))) l = K.zero) :
    Le K P (K.mul (K.add c c) (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l))
      (K.add (K.add (K.mul (K.add c c) (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l))
        (K.mul (K.mul c c) (K.add (K.add (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l)
            (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l))
          (K.add (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l)
            (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l)))))
        (lsum K (fun r => K.mul (w r) (dot3 K (e r) (e r))) l)) :=
  energy_tot K P c _ _ _ _ _ hc (cn_le_e K P w h ν a a' F e l hw hh hν st neutral)
    (young_sum K P c w (fun r => add3 K (a' r) (a r)) e hw l) (par_sum K P w a a' hw l)

end Ring
end CNResid3

#print axioms CNResid3.le_add2
#print axioms CNResid3.le_mul_l
#print axioms CNResid3.lsum_mono
#print axioms CNResid3.lsum_ext
#print axioms CNResid3.lsum_scale
#print axioms CNResid3.lsum_add2
#print axioms CNResid3.young_sum
#print axioms CNResid3.par_sum
#print axioms CNResid3.cn_energy_step
