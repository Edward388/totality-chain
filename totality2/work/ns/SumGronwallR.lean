/-
  ns/SumGronwallR.lean — T37 (goal G859c2-s6e, piece a): the conditional Gronwall bound for the whole right side
  R_n = K₀ + Σ_{t<n} b_t Z_t of the summed inequality, over an ordered ring (ns/SumGronwall). With c·Z_n ≤ R_n
  for all n, b_t ≥ 0, c ≥ 0, c ≠ 0, K₀ ≥ 0:
    cond_R    Σ_{t<n} b_t ≤ c  ⇒  R_n·(c − Σ_{t<n} b_t) ≤ c·K₀
    half_R    moreover Z_t ≥ 0 and 2·Σ_{t<n} b_t ≤ c  ⇒  R_n ≤ 2·K₀
  so the dissipation sum on the left of the summed inequality is bounded too (used to restart on the next piece).

  Lean 4 core plus ns/SumGronwall.
-/
import ns.SumGronwall

namespace SumGronwallR
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal EnstGronwall SumGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem rs_nn (K0 : R) (b Z : Nat → R) (hK : O.nn K0) (hb : ∀ t, O.nn (b t)) (hZ : ∀ t, O.nn (Z t)) (n : Nat) :
    O.nn (Rs K K0 b Z n) :=
  O.nn_add _ _ hK (sumN_nn K O.toCone _ (fun t => O.nn_mul _ _ (hb t) (hZ t)) n)

/-- **R_n·(c − Σ_{t<n} b_t) ≤ c·K₀** when Σ_{t<n} b_t ≤ c. -/
theorem cond_R (c K0 : R) (b Z : Nat → R) (hc : O.nn c) (hc0 : c ≠ K.zero) (h10 : K.one ≠ K.zero)
    (hK : O.nn K0) (hb : ∀ t, O.nn (b t))
    (hyp : ∀ n, Le K O.toCone (K.mul c (Z n)) (Rs K K0 b Z n)) (n : Nat)
    (hS : Le K O.toCone (sumN K b n) c) :
    Le K O.toCone (K.mul (Rs K K0 b Z n) (K.add c (K.neg (sumN K b n)))) (K.mul c K0) := by
  have hd : O.nn (K.add c (K.neg (sumN K b n))) := by
    obtain ⟨e, he, hE⟩ := hS
    have : K.add c (K.neg (sumN K b n)) = e := by rw [← hE]; lib_ring
    rw [this]; exact he
  have g := sum_gronwall K O c K0 b Z hc hb hyp n
  have g2 := le_mul_nn K O.toCone (K.add c (K.neg (sumN K b n))) _ _ hd g
  have w := weier K O c b hc hb n
  have w2 := le_mul_nn K O.toCone K0 _ _ hK w
  have t : Le K O.toCone (K.mul (pwr K c n) (K.mul (Rs K K0 b Z n) (K.add c (K.neg (sumN K b n)))))
      (K.mul (pwr K c n) (K.mul c K0)) := by
    refine le_trans' K O.toCone _ _ _ (le_eq K O _ _ ?_) (le_trans' K O.toCone _ _ _ g2 (le_trans' K O.toCone _ _ _
      (le_eq K O _ _ ?_) (le_trans' K O.toCone _ _ _ w2 (le_eq K O _ _ ?_))))
    · lib_ring
    · lib_ring
    · show K.mul K0 (K.mul c (pwr K c n)) = _; lib_ring
  exact le_of_mul_le K O (pwr K c n) _ _ (pwr_nn K O c hc n) (pwr_ne K O c hc0 h10 n) t

/-- **R_n ≤ 2·K₀** when 2·Σ_{t<n} b_t ≤ c and Z ≥ 0. -/
theorem half_R (c K0 : R) (b Z : Nat → R) (hc : O.nn c) (hc0 : c ≠ K.zero) (h10 : K.one ≠ K.zero)
    (hK : O.nn K0) (hb : ∀ t, O.nn (b t)) (hZ : ∀ t, O.nn (Z t))
    (hyp : ∀ n, Le K O.toCone (K.mul c (Z n)) (Rs K K0 b Z n)) (n : Nat)
    (hS2 : Le K O.toCone (K.add (sumN K b n) (sumN K b n)) c) :
    Le K O.toCone (Rs K K0 b Z n) (K.add K0 K0) := by
  have hSn : O.nn (sumN K b n) := sumN_nn K O.toCone b hb n
  have hR := rs_nn K O K0 b Z hK hb hZ n
  obtain ⟨e, he, hE⟩ := hS2
  have hS : Le K O.toCone (sumN K b n) c :=
    ⟨K.add (sumN K b n) e, O.nn_add _ _ hSn he, by rw [← hE]; lib_ring⟩
  have g := cond_R K O c K0 b Z hc hc0 h10 hK hb hyp n hS
  have g2 := le_add' K O.toCone _ _ _ _ g g
  have t : Le K O.toCone (K.mul c (Rs K K0 b Z n)) (K.mul c (K.add K0 K0)) := by
    refine le_trans' K O.toCone _ _ _ ⟨K.mul (Rs K K0 b Z n) e, O.nn_mul _ _ hR he, ?_⟩
      (le_trans' K O.toCone _ _ _ g2 (le_eq K O _ _ ?_))
    · rw [← hE]; lib_ring
    · lib_ring
  exact le_of_mul_le K O c _ _ hc hc0 t

end Gen
end SumGronwallR

#print axioms SumGronwallR.rs_nn
#print axioms SumGronwallR.cond_R
#print axioms SumGronwallR.half_R
