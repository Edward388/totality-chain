/-
  lib/TorsCons.lean — T46 shared library, cycle 692 (G546–G550): closed form of 2-torsion translations and agreement with the Z/4 × Z/2 points.

  y² = x(x + a²)(x + b²), P = (ab, ab(a+b)):
    tauTa_P   w'(ab + a²) = 1 ⇒ τ_{T_a}(P) = (−ab, ab(b − a))        (form of TwoTorsAB.tauA_on, α = a², β = b²)
    tauTb_P   w''(ab + b²) = 1 ⇒ τ_{T_b}(P) = (−ab, ab(a − b))
    tau0_P    w·ab = 1 ⇒ τ₀(P) = (ab, −ab(a + b)) = −P
    tau0_Ta   w·(−a²) = 1 ⇒ τ₀(T_a) = (−b², 0) = T_b
    tau_neg   τ_T(x, −y) = (x', −y')
    tauA_inv  zα(α − β) = 1 ⇒ τ_{T_α} is an involution
  Lean 4 core only, no axioms.
-/
import lib.Z4Z2Tors

namespace LibTorsCons
open DetChain LibRing

variable {R : Type} (K : CRing R) (a b : R)

theorem tauTa_P (w' : R) (hw : K.mul w' (K.add (K.mul a b) (K.mul a a)) = K.one) :
    sub K (K.mul (K.mul (K.mul a a) (sub K (K.mul a a) (K.mul b b))) w') (K.mul a a) = K.neg (K.mul a b) ∧
    K.neg (K.mul (K.mul (K.mul (K.mul a a) (sub K (K.mul a a) (K.mul b b))) (K.mul (K.mul a b) (K.add a b))) (K.mul w' w'))
      = K.mul (K.mul a b) (sub K b a) := by
  refine ⟨?_, ?_⟩
  · lib_lc K [hw] [K.mul a (sub K a b)]
  · lib_lc K [hw] [K.neg (K.mul (K.mul (K.mul a b) (sub K a b)) (K.add K.one (K.mul w' (K.add (K.mul a b) (K.mul a a)))))]

theorem tauTb_P (w' : R) (hw : K.mul w' (K.add (K.mul a b) (K.mul b b)) = K.one) :
    sub K (K.mul (K.mul (K.mul b b) (sub K (K.mul b b) (K.mul a a))) w') (K.mul b b) = K.neg (K.mul a b) ∧
    K.neg (K.mul (K.mul (K.mul (K.mul b b) (sub K (K.mul b b) (K.mul a a))) (K.mul (K.mul a b) (K.add a b))) (K.mul w' w'))
      = K.mul (K.mul a b) (sub K a b) := by
  refine ⟨?_, ?_⟩
  · lib_lc K [hw] [K.mul b (sub K b a)]
  · lib_lc K [hw] [K.neg (K.mul (K.mul (K.mul a b) (sub K b a)) (K.add K.one (K.mul w' (K.add (K.mul a b) (K.mul b b)))))]

theorem tau0_P (w : R) (hw : K.mul w (K.mul a b) = K.one) :
    K.mul (K.mul (K.mul a a) (K.mul b b)) w = K.mul a b ∧
    K.neg (K.mul (K.mul (K.mul (K.mul a a) (K.mul b b)) (K.mul (K.mul a b) (K.add a b))) (K.mul w w))
      = K.neg (K.mul (K.mul a b) (K.add a b)) := by
  refine ⟨?_, ?_⟩
  · lib_lc K [hw] [K.mul a b]
  · lib_lc K [hw] [K.neg (K.mul (K.mul (K.mul a b) (K.add a b)) (K.add K.one (K.mul w (K.mul a b))))]

theorem tau0_Ta (w : R) (hw : K.mul w (K.neg (K.mul a a)) = K.one) :
    K.mul (K.mul (K.mul a a) (K.mul b b)) w = K.neg (K.mul b b) ∧
    K.neg (K.mul (K.mul (K.mul (K.mul a a) (K.mul b b)) K.zero) (K.mul w w)) = K.zero := by
  refine ⟨?_, by lib_ring⟩
  lib_lc K [hw] [K.neg (K.mul b b)]

theorem tau_neg (v y w : R) :
    K.neg (K.mul (K.mul v (K.neg y)) (K.mul w w)) = K.neg (K.neg (K.mul (K.mul v y) (K.mul w w))) := by lib_ring

/-- **τ_{T_α} is an involution** (original coordinates). -/
theorem tauA_inv (α β x y w' z : R) (hw : K.mul w' (K.add x α) = K.one) (hz : K.mul z (K.mul α (sub K α β)) = K.one) :
    sub K (K.mul (K.mul α (sub K α β)) (K.mul z (K.add x α))) α = x ∧
    K.neg (K.mul (K.mul (K.mul α (sub K α β)) (K.neg (K.mul (K.mul (K.mul α (sub K α β)) y) (K.mul w' w'))))
      (K.mul (K.mul z (K.add x α)) (K.mul z (K.add x α)))) = y := by
  obtain ⟨h1, h2⟩ := LibTwoTors.tauT_inv K (K.mul α (sub K α β)) (K.add x α) y w' z hw hz
  refine ⟨?_, h2⟩
  rw [h1]; lib_ring

end LibTorsCons

#print axioms LibTorsCons.tauTa_P
#print axioms LibTorsCons.tauTb_P
#print axioms LibTorsCons.tau0_P
#print axioms LibTorsCons.tau0_Ta
#print axioms LibTorsCons.tauA_inv

#print axioms LibTorsCons.tau_neg
