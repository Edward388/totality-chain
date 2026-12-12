/-
  ns/PowFactor.lean — T37 (goal G859c2h, piece c): the Gronwall factor of TruncRateUpto split off, over an ordered
  field with inverses. With ν·ν⁻¹ = 1:
    pwr_factor   (ν + hα)^T = ν^T·(1 + hαν⁻¹)^T,
    pwr_mul      (x)^(T₁ + T₂) = x^T₁·x^T₂,
  so with PowBound.pow_le_two, (ν + hα)^T ≤ ν^T·2^k whenever T is cut into k pieces of length m with 2m·hαν⁻¹ ≤ 1 —
  a bound depending only on T·h, uniform as h → 0.

  Lean 4 core plus ns/EnstGronwall (pwr).
-/
import ns.EnstGronwall

namespace PowFactor
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

section Gen
variable {R : Type} (K : CRing R)

theorem pwr_factor (ν hα iν : R) (hν : K.mul ν iν = K.one) : ∀ T : Nat,
    pwr K (K.add ν hα) T = K.mul (pwr K ν T) (pwr K (K.add K.one (K.mul hα iν)) T)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | T + 1 => by
    show K.mul (K.add ν hα) (pwr K (K.add ν hα) T)
      = K.mul (K.mul ν (pwr K ν T)) (K.mul (K.add K.one (K.mul hα iν)) (pwr K (K.add K.one (K.mul hα iν)) T))
    rw [pwr_factor ν hα iν hν T]
    calc K.mul (K.add ν hα) (K.mul (pwr K ν T) (pwr K (K.add K.one (K.mul hα iν)) T))
        = K.add (K.mul ν (K.mul (pwr K ν T) (pwr K (K.add K.one (K.mul hα iν)) T)))
            (K.mul hα (K.mul (pwr K ν T) (pwr K (K.add K.one (K.mul hα iν)) T))) := by lib_ring
      _ = K.add (K.mul ν (K.mul (pwr K ν T) (pwr K (K.add K.one (K.mul hα iν)) T)))
            (K.mul (K.mul hα (K.mul ν iν)) (K.mul (pwr K ν T) (pwr K (K.add K.one (K.mul hα iν)) T))) := by
          rw [hν]; lib_ring
      _ = _ := by lib_ring

theorem pwr_mul (x : R) (T₁ : Nat) : ∀ T₂ : Nat, pwr K x (T₁ + T₂) = K.mul (pwr K x T₁) (pwr K x T₂)
  | 0 => by show pwr K x T₁ = K.mul (pwr K x T₁) K.one; lib_ring
  | T₂ + 1 => by
    show K.mul x (pwr K x (T₁ + T₂)) = K.mul (pwr K x T₁) (K.mul x (pwr K x T₂))
    rw [pwr_mul x T₁ T₂]; lib_ring

end Gen

end PowFactor

#print axioms PowFactor.pwr_factor
#print axioms PowFactor.pwr_mul
