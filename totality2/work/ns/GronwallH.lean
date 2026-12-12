/-
  ns/GronwallH.lean — T37 (goal G859c2h, piece e): the Gronwall factor of the truncation Cauchy estimate, uniform in
  the time step, over an ordered field with inverses. For ν ≥ 0 with ν·ν⁻¹ = 1, hα·ν⁻¹ ≥ 0 and 2m·hαν⁻¹ ≤ 1:
    gronwall_h   (ν + hα)^(m·k) ≤ ν^(m·k)·2^k.
  With T = m·k steps and m ≈ ν/(2hα), k ≈ 2Thα/ν = 2(T·h)α/ν depends only on the time T·h: the factor in
  LargeCauchy.large_cauchy stays bounded as h → 0 at fixed window length.

  Lean 4 core plus ns/GronwallFactor.
-/
import ns.GronwallFactor

namespace GronwallH
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **(ν + hα)^(m·k) ≤ ν^(m·k)·2^k** -/
theorem gronwall_h (ν hα iν : R) (hν : O.nn ν) (hνi : K.mul ν iν = K.one) (ha : O.nn (K.mul hα iν)) (m k : Nat)
    (hm : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K m) (K.mul hα iν))) K.one) :
    Le K O.toCone (pwr K (K.add ν hα) (m * k)) (K.mul (pwr K ν (m * k)) (pwr K (K.add K.one K.one) k)) := by
  rw [PowFactor.pwr_factor K ν hα iν hνi (m * k)]
  exact le_mul_nn K O.toCone _ _ _ (pwr_nn K O ν hν _) (GronwallFactor.factor_pow K O (K.mul hα iν) ha m hm k)

end Gen

end GronwallH

#print axioms GronwallH.gronwall_h
