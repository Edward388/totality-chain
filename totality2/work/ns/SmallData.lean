/-
  ns/SmallData.lean — T37 cycle 74: the small-data global comparison (discrete).

  Lean 4 core plus NSChain (Cone, Le) and ns/Riccati (le_add, le_mul_left), lib/RingTac.
  A nonnegative sequence with
      z_{k+1} ≤ z_k − a z_k + b z_k²      (a = hνλ₁ dissipation, b = hC the transfer constant)
  and b z_0 ≤ a is non-increasing for all k:  z_{k+1} ≤ z_k ≤ z_0.
  This is the shape of the 3D small-data global theorem (Z_0 ≤ ν²λ₁/C): once the transfer bound
  Z' ≤ −νλ₁Z + CZ² holds with C uniform in the truncation (R1), every truncation with small enstrophy
  stays small forever.
    small_step    b z ≤ a, z ≥ 0  ⇒  z − a z + b z² ≤ z
    small_global  z_k ≤ z_0 and b z_k ≤ a for every k
-/
import ns.Riccati

namespace SmallData
open DetChain NSChain LibRing

variable {R : Type} (K : CRing R)

theorem small_step (P : Cone K) (z a b : R) (hz : P.nn z) (h : Le K P (K.mul b z) a) :
    Le K P (K.add (sub K z (K.mul a z)) (K.mul b (K.mul z z))) z := by
  cases h with
  | intro d hd =>
    refine ⟨K.mul d z, P.nn_mul _ _ hd.1 hz, ?_⟩
    rw [← hd.2]; lib_ring

theorem small_global (P : Cone K) (z : Nat → R) (a b : R) (hz : ∀ k, P.nn (z k)) (hb : P.nn b)
    (step : ∀ k, Le K P (z (k + 1)) (K.add (sub K (z k) (K.mul a (z k))) (K.mul b (K.mul (z k) (z k)))))
    (h0 : Le K P (K.mul b (z 0)) a) :
    ∀ k, Le K P (z k) (z 0) ∧ Le K P (K.mul b (z k)) a
  | 0 => ⟨le_refl' K P _, h0⟩
  | k + 1 => by
    have ⟨ih1, ih2⟩ := small_global P z a b hz hb step h0 k
    have dec : Le K P (z (k + 1)) (z k) := le_trans' K P _ _ _ (step k) (small_step K P (z k) a b (hz k) ih2)
    exact ⟨le_trans' K P _ _ _ dec ih1,
      le_trans' K P _ _ _ (Riccati.le_mul_left K P b _ _ hb dec) ih2⟩

end SmallData

#print axioms SmallData.small_step
#print axioms SmallData.small_global
