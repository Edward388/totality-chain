/-
  ym/ThetaDBound3 — T45, G78m 6f-A′-1 (amplification for ϑ₄″-type sums): the scaled form of ThetaDBound.th4d_bound.
  The ϑ₄ bounds of ThetaBound3 come with a scale (|C·ϑ₄| ≲ β, no division), so the derivative bound is restated
  with the same scale S ≥ 0:
    th4d_scaled   |S b| ≤ β₁, |S b₂| ≤ β₂  ⇒  |S · a · b′| ≤ β₂U′ + U′β₂ + S E′ + a′β₁
  where a = ϑ₃⁽ᴺ⁾(y), b = ϑ₄⁽ᴺ⁾(y), b₂ = ϑ₄⁽ᴺ⁾(y²), a′ = U_N(c²y^{c²}), b′ = T_N(c²y^{c²}) = Σ(−1)^c c² y^{c²},
  U′ = U_N(2c² y^{2c²}), E′ = (2N+1)·2Mn(N) y^{(N+1)²}.  S = 1 gives back th4d_bound.
  Lean 4 core only, no axioms.
-/
import ym.ThetaDBound

namespace ThetaDBound3

open YMChain LinkIntegral SU2Char ThetaDup5 ThetaDErr2 ThetaDeriv ThetaDErr3 ThetaDBound

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **scaled ϑ₄′ bound** -/
theorem th4d_scaled (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N : Nat)
    (S β1 β2 : R) (hS : O.le K.zero S) (hβ2 : O.le K.zero β2)
    (hb : O.le (K.neg β1) (K.mul S (AltDiff.tS K (fun c => pwR K y (c * c)) N))
      ∧ O.le (K.mul S (AltDiff.tS K (fun c => pwR K y (c * c)) N)) β1)
    (hb2 : O.le (K.neg β2) (K.mul S (AltDiff.tS K (f2 K y) N)) ∧ O.le (K.mul S (AltDiff.tS K (f2 K y) N)) β2) :
    O.le (K.neg (K.add (K.add (K.add (K.mul β2 (AltDiff.tU K (f2d K y) N)) (K.mul (AltDiff.tU K (f2d K y) N) β2))
          (K.mul S (QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (K.mul (cN K (Mn N)) (pwR K y ((N + 1) * (N + 1))))) (2 * N + 1))))
        (K.mul (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N) β1)))
      (K.mul S (K.mul (AltDiff.tU K (fun c => pwR K y (c * c)) N) (AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N)))
    ∧ O.le (K.mul S (K.mul (AltDiff.tU K (fun c => pwR K y (c * c)) N) (AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N)))
      (K.add (K.add (K.add (K.mul β2 (AltDiff.tU K (f2d K y) N)) (K.mul (AltDiff.tU K (f2d K y) N) β2))
          (K.mul S (QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (K.mul (cN K (Mn N)) (pwR K y ((N + 1) * (N + 1))))) (2 * N + 1))))
        (K.mul (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N) β1)) := by
  have e := dup_deriv K y N
  have dE := derr K O h1 y hy0 hy1 N
  have hnn' : ∀ c, O.le K.zero (f2d K y c) := fun c =>
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (pw_nn K O y hy0 h1 _)
  have hU' := tU_nn K O h1 (f2d K y) hnn' N
  have hb2' := AltDiff.t_bnd K O (f2d K y) (f2d K y) (fun k => ⟨O.le_trans _ _ _ (by
      have := Signed.neg_le_neg K O _ _ (hnn' k)
      rw [show K.neg K.zero = K.zero by lib_ring] at this
      exact this) (hnn' k), O.le_refl _⟩) N
  have ha' : O.le K.zero (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N) :=
    tU_nn K O h1 _ (fun c => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (pw_nn K O y hy0 h1 _)) N
  have hts : AltDiff.tS K (fun c => K.mul (cN K (2 * (c * c))) (pwR K y (2 * (c * c)))) N = AltDiff.tS K (f2d K y) N := rfl
  rw [hts] at e
  have dS := mul_bnd K O S _ _ hS dE
  generalize AltDiff.tU K (fun c => pwR K y (c * c)) N = a at e ⊢
  generalize AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N = b' at e ⊢
  generalize AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N = a' at e ha' ⊢
  generalize AltDiff.tS K (fun c => pwR K y (c * c)) N = b at e hb ⊢
  generalize AltDiff.tS K (f2 K y) N = b2 at e hb2 ⊢
  generalize AltDiff.tS K (f2d K y) N = b2' at e hb2' ⊢
  generalize AltDiff.tU K (f2d K y) N = U' at hb2' hU' ⊢
  generalize (errD K y N).2 = Er at e dS ⊢
  generalize QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (K.mul (cN K (Mn N)) (pwR K y ((N + 1) * (N + 1))))) (2 * N + 1) = Eb at dS ⊢
  have key : K.mul S (K.mul a b') = K.add (K.add (K.add (K.mul (K.mul S b2) b2') (K.mul b2' (K.mul S b2))) (K.mul S Er))
      (K.neg (K.mul a' (K.mul S b))) := by
    have s : K.mul S (K.mul a b') = K.add (K.mul S (K.add (K.mul a b') (K.mul a' b))) (K.neg (K.mul a' (K.mul S b))) := by
      lib_ring
    rw [s, e]; lib_ring
  rw [key]
  have p1 := pb K O (K.mul S b2) b2' β2 U' hβ2 hb2 hb2'
  have p2 := pb K O b2' (K.mul S b2) U' β2 hU' hb2' hb2
  have p3 := neg_bnd K O _ _ (mul_bnd K O a' β1 (K.mul S b) ha' hb)
  exact add_bnd K O _ _ _ _ (add_bnd K O _ _ _ _ (add_bnd K O _ _ _ _ p1 p2) dS) p3

end ThetaDBound3

#print axioms ThetaDBound3.th4d_scaled
