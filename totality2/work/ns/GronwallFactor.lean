/-
  ns/GronwallFactor.lean — T37 (goal G859c2h, piece d): the Gronwall factor bounded by the window length, over an
  ordered ring. For a ≥ 0 and 2m·a ≤ 1:
    factor_pow   (1 + a)^(m·k) ≤ 2^k,
  so with PowFactor.pwr_factor, (ν + hα)^(m·k) ≤ ν^(m·k)·2^k where k ≈ 2·T·hα/ν depends only on T·h — the constant of
  TruncRateUpto stays bounded as h → 0 at fixed window length (G859c2h).

  Lean 4 core plus ns/PowBound, ns/PowFactor, ns/WeightedCS.
-/
import ns.PowBound
import ns.PowFactor
import ns.WeightedCS

namespace GronwallFactor
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **(1 + a)^(m·k) ≤ 2^k** -/
theorem factor_pow (a : R) (ha : O.nn a) (m : Nat)
    (hm : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K m) a)) K.one) :
    ∀ k : Nat, Le K O.toCone (pwr K (K.add K.one a) (m * k)) (pwr K (K.add K.one K.one) k)
  | 0 => le_refl' K O.toCone _
  | k + 1 => by
    have ih := factor_pow a ha m hm k
    have h1 := PowBound.pow_le_two K O a ha m hm
    have e : pwr K (K.add K.one a) (m * (k + 1)) = K.mul (pwr K (K.add K.one a) (m * k)) (pwr K (K.add K.one a) m) :=
      PowFactor.pwr_mul K (K.add K.one a) (m * k) m
    rw [e]
    have nP : O.nn (pwr K (K.add K.one a) (m * k)) :=
      pwr_nn K O _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) ha) _
    have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    have s := WeightedCS.le_mul_both' K O.toCone _ _ _ _ nP n2 ih h1
    refine le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.mul (pwr K (K.add K.one K.one) k) (K.add K.one K.one)) K.zero
      = K.mul (K.add K.one K.one) (pwr K (K.add K.one K.one) k)
    lib_ring

end Gen

end GronwallFactor

#print axioms GronwallFactor.factor_pow
