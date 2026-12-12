/-
  ns/PowBound.lean — T37 (goal G859c2h, piece b): a root-free bound for (1 + a)^m, over an ordered ring. For a ≥ 0:
    weier      (1 + a)^m · (1 − m·a) ≤ 1                   (Weierstrass; the step loses (m + 1)a²(1 + a)^m ≥ 0)
    pow_le_two 2·m·a ≤ 1  ⇒  (1 + a)^m ≤ 2
  so (1 + hα/ν)^n ≤ 2^⌈2nhα/ν⌉: the Gronwall factor (ν + hα)^T/ν^T of TruncRateUpto stays bounded uniformly as
  h → 0 with T·h fixed (G859c2h).

  Lean 4 core plus ns/EnstGronwall (pwr).
-/
import ns.EnstGronwall

namespace PowBound
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **(1 + a)^m (1 − m a) ≤ 1** -/
theorem weier (a : R) (ha : O.nn a) : ∀ m : Nat,
    Le K O.toCone (K.mul (pwr K (K.add K.one a) m) (K.add K.one (K.neg (K.mul (castN K m) a)))) K.one
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (K.mul K.one (K.add K.one (K.neg (K.mul K.zero a)))) K.zero = K.one; lib_ring⟩
  | m + 1 => by
    have ih := weier a ha m
    have hP : O.nn (pwr K (K.add K.one a) m) := pwr_nn K O _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) ha) m
    -- loss term (m + 1) a² (1 + a)^m ≥ 0
    have hL : O.nn (K.mul (K.add K.one (castN K m)) (K.mul (K.mul a a) (pwr K (K.add K.one a) m))) :=
      O.nn_mul _ _ (RatModel.nn_cast K O.toCone (m + 1)) (O.nn_mul _ _ (O.nn_sq a) hP)
    refine le_trans' K O.toCone _ _ _ ⟨_, hL, ?_⟩ ih
    show K.add (K.mul (K.mul (K.add K.one a) (pwr K (K.add K.one a) m))
        (K.add K.one (K.neg (K.mul (K.add K.one (castN K m)) a))))
        (K.mul (K.add K.one (castN K m)) (K.mul (K.mul a a) (pwr K (K.add K.one a) m)))
      = K.mul (pwr K (K.add K.one a) m) (K.add K.one (K.neg (K.mul (castN K m) a)))
    lib_ring

/-- **2ma ≤ 1 ⇒ (1 + a)^m ≤ 2** -/
theorem pow_le_two (a : R) (ha : O.nn a) (m : Nat)
    (hm : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K m) a)) K.one) :
    Le K O.toCone (pwr K (K.add K.one a) m) (K.add K.one K.one) := by
  have w := weier K O a ha m
  have hP : O.nn (pwr K (K.add K.one a) m) := pwr_nn K O _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) ha) m
  -- 2ma + d = 1, hence P + P·d = 2·P(1 − ma) ≤ 2
  have ⟨d, hd, e⟩ := hm
  have h2 := le_mul_nn K O.toCone (K.add K.one K.one) _ _
    (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) w
  refine le_trans' K O.toCone _ _ _ (le_trans' K O.toCone _ _ _ ⟨K.mul (pwr K (K.add K.one a) m) d, O.nn_mul _ _ hP hd, ?_⟩ h2)
    ⟨K.zero, O.nn_zero, by lib_ring⟩
  calc K.add (pwr K (K.add K.one a) m) (K.mul (pwr K (K.add K.one a) m) d)
      = K.add (K.mul (K.add K.one K.one) (K.mul (pwr K (K.add K.one a) m) (K.add K.one (K.neg (K.mul (castN K m) a)))))
          (K.mul (pwr K (K.add K.one a) m) (K.add (K.add (K.mul (K.add K.one K.one) (K.mul (castN K m) a)) d)
            (K.neg K.one))) := by lib_ring
    _ = K.mul (K.add K.one K.one) (K.mul (pwr K (K.add K.one a) m) (K.add K.one (K.neg (K.mul (castN K m) a)))) := by
          rw [e]; lib_ring

end Gen

end PowBound

#print axioms PowBound.weier
#print axioms PowBound.pow_le_two
