/-
  ns/WindowBound.lean — T37 (goal G795b, piece d): the chained window bound is monotone in the per-window factor,
  over an ordered ring. For 0 ≤ c ≤ c′ and d₀, s₀ ≥ 0:
    le_mul2      0 ≤ a ≤ a′, 0 ≤ b ≤ b′ ⇒ ab ≤ a′b′,
    pwr_mono     c^K ≤ c′^K,
    chain_mono   c^K d₀ + c s₀ Σ_{j<K} c^j ≤ c′^K d₀ + c′ s₀ Σ_{j<K} c′^j,
    chain_bound  a bound of WindowShift.scale_chain form with factor c passes to any c′ ≥ c,
  so with WindowFactor.window_factor (c ≤ 2^k) the large-data window chain has the explicit factor 2^k per window.

    factor_chain with WindowFactor: a scale_chain bound with c = (ν + hα)^(m·k)(ν⁻¹)^(m·k) holds with c′ = 2^k.

  Lean 4 core plus ns/WindowChain, ns/ForceSob, ns/WindowFactor.
-/
import ns.WindowChain
import ns.ForceSob
import ns.WindowFactor

namespace WindowBound
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- 0 ≤ a ≤ a′, 0 ≤ b ≤ b′ ⇒ ab ≤ a′b′ -/
theorem le_mul2 (a a' b b' : R) (ha : O.nn a) (hb' : O.nn b') (hab : Le K O.toCone a a') (hbb : Le K O.toCone b b') :
    Le K O.toCone (K.mul a b) (K.mul a' b') :=
  le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone a _ _ ha hbb) (ForceSob.le_mul_right' K O.toCone hab hb')

/-- c^K ≤ c′^K -/
theorem pwr_mono (c c' : R) (hc : O.nn c) (hc' : O.nn c') (h : Le K O.toCone c c') :
    ∀ n : Nat, Le K O.toCone (pwr K c n) (pwr K c' n)
  | 0 => le_refl' K O.toCone _
  | n + 1 => le_mul2 K O c c' (pwr K c n) (pwr K c' n) hc (pwr_nn K O c' hc' n) h (pwr_mono c c' hc hc' h n)

theorem sum_pwr_nn (c : R) (hc : O.nn c) : ∀ n : Nat, O.nn (sumN K (pwr K c) n)
  | 0 => O.nn_zero
  | n + 1 => O.nn_add _ _ (sum_pwr_nn c hc n) (pwr_nn K O c hc n)

/-- **the chained bound is monotone in the factor** -/
theorem chain_mono (c c' d0 s0 : R) (hc : O.nn c) (hc' : O.nn c') (h : Le K O.toCone c c') (hd0 : O.nn d0)
    (hs0 : O.nn s0) (n : Nat) :
    Le K O.toCone (K.add (K.mul (pwr K c n) d0) (K.mul (K.mul c s0) (sumN K (pwr K c) n)))
      (K.add (K.mul (pwr K c' n) d0) (K.mul (K.mul c' s0) (sumN K (pwr K c') n))) :=
  le_add' K O.toCone _ _ _ _
    (ForceSob.le_mul_right' K O.toCone (pwr_mono K O c c' hc hc' h n) hd0)
    (le_mul2 K O _ _ _ _ (O.nn_mul _ _ hc hs0) (sum_pwr_nn K O c' hc' n)
      (ForceSob.le_mul_right' K O.toCone h hs0)
      (sum_le K O.toCone _ _ (pwr_mono K O c c' hc hc' h) n))

/-- **pass a chained window bound to a larger factor** -/
theorem chain_bound (c c' s0 : R) (d : Nat → R) (hc : O.nn c) (hc' : O.nn c') (h : Le K O.toCone c c')
    (hd0 : O.nn (d 0)) (hs0 : O.nn s0)
    (hch : ∀ n : Nat, Le K O.toCone (d n) (K.add (K.mul (pwr K c n) (d 0)) (K.mul (K.mul c s0) (sumN K (pwr K c) n))))
    (n : Nat) :
    Le K O.toCone (d n) (K.add (K.mul (pwr K c' n) (d 0)) (K.mul (K.mul c' s0) (sumN K (pwr K c') n))) :=
  le_trans' K O.toCone _ _ _ (hch n) (chain_mono K O c c' (d 0) s0 hc hc' h hd0 hs0 n)

/-- **the window chain with the explicit factor 2^k per window** -/
theorem factor_chain (ν hα iν s0 : R) (m k : Nat) (d : Nat → R) (hν : O.nn ν) (hνi : K.mul ν iν = K.one)
    (hiν : O.nn iν) (ha : O.nn (K.mul hα iν))
    (hm : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K m) (K.mul hα iν))) K.one)
    (hc : O.nn (K.mul (pwr K (K.add ν hα) (m * k)) (pwr K iν (m * k)))) (hd0 : O.nn (d 0)) (hs0 : O.nn s0)
    (hch : ∀ n : Nat, Le K O.toCone (d n)
      (K.add (K.mul (pwr K (K.mul (pwr K (K.add ν hα) (m * k)) (pwr K iν (m * k))) n) (d 0))
        (K.mul (K.mul (K.mul (pwr K (K.add ν hα) (m * k)) (pwr K iν (m * k))) s0)
          (sumN K (pwr K (K.mul (pwr K (K.add ν hα) (m * k)) (pwr K iν (m * k)))) n))))
    (n : Nat) :
    Le K O.toCone (d n) (K.add (K.mul (pwr K (pwr K (K.add K.one K.one) k) n) (d 0))
      (K.mul (K.mul (pwr K (K.add K.one K.one) k) s0) (sumN K (pwr K (pwr K (K.add K.one K.one) k)) n))) :=
  chain_bound K O _ _ s0 d hc
    (pwr_nn K O _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) k)
    (WindowFactor.window_factor K O ν hα iν hν hνi hiν ha m k hm) hd0 hs0 hch n

end Gen

end WindowBound

#print axioms WindowBound.le_mul2
#print axioms WindowBound.pwr_mono
#print axioms WindowBound.sum_pwr_nn
#print axioms WindowBound.chain_mono
#print axioms WindowBound.chain_bound
#print axioms WindowBound.factor_chain
