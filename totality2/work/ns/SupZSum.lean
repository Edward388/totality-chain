/-
  ns/SupZSum.lean — G795-C3 (size side, conditional): a uniform enstrophy level gives the H² time sum. With the step
  and mixed Young bound of ns/AsumMixedZ and Z_t ≤ Zb for t < n,
      m·ν·Z_n + h·D·Σ_{t<n} A_{t+1} ≤ m·ν·Z_0 + h·b·A_0 + h·C·n·Zb³,
  so S_A ≤ (mνZ_0 + h b A_0 + T·C·Zb³)/D on [0, T = n h], and with ns/SAZBound, ns/ErrAZ and ns/TruncClose the
  truncation comparison closes on every window where the enstrophy level Zb is uniform in the cutoff.
    cube_le, sum_cube_le, sa_supz
  Lean 4 core plus ns/AsumMixedZ, ns/WeightedCS.
-/
import ns.AsumMixedZ
import ns.WeightedCS

namespace SupZSum
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem cube_le (Z Zb : R) (hZ : O.nn Z) (hZb : O.nn Zb) (h : Le K O.toCone Z Zb) :
    Le K O.toCone (K.mul Z (K.mul Z Z)) (K.mul Zb (K.mul Zb Zb)) :=
  WeightedCS.le_mul_both' K O.toCone Z Zb (K.mul Z Z) (K.mul Zb Zb) hZ (O.nn_mul _ _ hZb hZb) h
    (WeightedCS.le_mul_both' K O.toCone Z Zb Z Zb hZ hZb h h)

theorem sum_cube_le (Zb : R) (Z : Nat → R) (hZ : ∀ t, O.nn (Z t)) (hZb : O.nn Zb) :
    ∀ n, (∀ t, t < n → Le K O.toCone (Z t) Zb) →
      Le K O.toCone (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n) (K.mul (castN K n) (K.mul Zb (K.mul Zb Zb)))
  | 0, _ => ⟨K.zero, O.nn_zero, by
      show K.add K.zero K.zero = K.mul K.zero (K.mul Zb (K.mul Zb Zb))
      lib_ring⟩
  | n + 1, hz => by
    have ih := sum_cube_le Zb Z hZ hZb n (fun t ht => hz t (Nat.lt_succ_of_lt ht))
    have c := cube_le K O (Z n) Zb (hZ n) hZb (hz n (Nat.lt_succ_self n))
    have s := le_add' K O.toCone _ _ _ _ ih c
    show Le K O.toCone (K.add (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n) (K.mul (Z n) (K.mul (Z n) (Z n))))
      (K.mul (K.add K.one (castN K n)) (K.mul Zb (K.mul Zb Zb)))
    have e : K.add (K.mul (castN K n) (K.mul Zb (K.mul Zb Zb))) (K.mul Zb (K.mul Zb Zb))
        = K.mul (K.add K.one (castN K n)) (K.mul Zb (K.mul Zb Zb)) := by
      generalize castN K n = x
      lib_ring
    rw [e] at s
    exact s

/-- **H² time sum from a uniform enstrophy level.** -/
theorem sa_supz (ν h m a b C D Zb : R) (Z A T : Nat → R) (hh : O.nn h) (hm : O.nn m) (hb : O.nn b) (hC : O.nn C)
    (hZb : O.nn Zb) (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul h (T t))))
    (hmix : ∀ t, Le K O.toCone (K.mul m (T t))
      (K.add (K.add (K.mul a (A (t + 1))) (K.mul b (A t))) (K.mul C (K.mul (Z t) (K.mul (Z t) (Z t))))))
    (hD : Le K O.toCone (K.add D (K.add a b)) (K.mul m (K.mul ν ν))) (n : Nat)
    (hsup : ∀ t, t < n → Le K O.toCone (Z t) Zb) :
    Le K O.toCone (K.add (K.mul m (K.mul ν (Z n))) (K.mul h (K.mul D (sumN K (fun t => A (t + 1)) n))))
      (K.add (K.add (K.mul m (K.mul ν (Z 0))) (K.mul h (K.mul b (A 0))))
        (K.mul h (K.mul C (K.mul (castN K n) (K.mul Zb (K.mul Zb Zb)))))) :=
  le_trans' K O.toCone _ _ _ (AsumMixedZ.asum_mixed_z K O ν h m a b C D Z A T hh hm hb hA step hmix hD n)
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _)
      (le_mul_nn K O.toCone h _ _ hh (le_mul_nn K O.toCone C _ _ hC (sum_cube_le K O Zb Z hZ hZb n hsup))))

end Gen
end SupZSum

#print axioms SupZSum.cube_le
#print axioms SupZSum.sum_cube_le
#print axioms SupZSum.sa_supz
