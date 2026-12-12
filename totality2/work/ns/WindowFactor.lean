/-
  ns/WindowFactor.lean — T37 (goal G795b, piece c): the per-window factor of WindowShift.large_chain is bounded by a
  power of two depending only on the window length in time, over an ordered field with inverses. With n = m·k steps,
  ν·ν⁻¹ = 1, hα·ν⁻¹ ≥ 0 and 2m·hαν⁻¹ ≤ 1 (GronwallH):
    window_factor   (ν + hα)^(m·k)·(ν⁻¹)^(m·k) ≤ 2^k,
  so c = P (ν⁻¹)^n in large_chain is at most 2^k with k ≈ 2(n·h)α/ν, uniformly as h → 0.

  Lean 4 core plus ns/GronwallH, ns/WindowShift.
-/
import ns.GronwallH
import ns.WindowShift

namespace WindowFactor
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **(ν + hα)^(m·k)·(ν⁻¹)^(m·k) ≤ 2^k** -/
theorem window_factor (ν hα iν : R) (hν : O.nn ν) (hνi : K.mul ν iν = K.one) (hiν : O.nn iν)
    (ha : O.nn (K.mul hα iν)) (m k : Nat)
    (hm : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K m) (K.mul hα iν))) K.one) :
    Le K O.toCone (K.mul (pwr K (K.add ν hα) (m * k)) (pwr K iν (m * k))) (pwr K (K.add K.one K.one) k) := by
  have g := GronwallH.gronwall_h K O ν hα iν hν hνi ha m k hm
  have s := le_mul_nn K O.toCone (pwr K iν (m * k)) _ _ (pwr_nn K O iν hiν (m * k)) g
  have e1 : K.mul (pwr K iν (m * k)) (pwr K (K.add ν hα) (m * k))
      = K.mul (pwr K (K.add ν hα) (m * k)) (pwr K iν (m * k)) := by lib_ring
  have e2 : K.mul (pwr K iν (m * k)) (K.mul (pwr K ν (m * k)) (pwr K (K.add K.one K.one) k))
      = pwr K (K.add K.one K.one) k := by
    calc K.mul (pwr K iν (m * k)) (K.mul (pwr K ν (m * k)) (pwr K (K.add K.one K.one) k))
        = K.mul (K.mul (pwr K ν (m * k)) (pwr K iν (m * k))) (pwr K (K.add K.one K.one) k) := by lib_ring
      _ = K.mul K.one (pwr K (K.add K.one K.one) k) := by rw [WindowShift.pwr_inv K ν iν hνi (m * k)]
      _ = pwr K (K.add K.one K.one) k := by lib_ring
  rw [e1, e2] at s
  exact s

end Gen

end WindowFactor

#print axioms WindowFactor.window_factor
