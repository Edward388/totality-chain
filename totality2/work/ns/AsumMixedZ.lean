/-
  ns/AsumMixedZ.lean — T37 (goal G859c2-s3m, piece a): the time sum of YoungCubic2 keeping the final enstrophy on the
  left, over an ordered ring. With the step Q_{t+1} ≤ νZ_t + h·T_t, the mixed bound m·T_t ≤ a·A_{t+1} + b·A_t + C·Z_t³
  and D + a + b ≤ m·ν²:
      m·ν·Z_n + h·D·Σ_{t<n} A_{t+1} ≤ m·ν·Z_0 + h·b·A_0 + h·C·Σ_{t<n} Z_t³,
  the input of a local-time enstrophy bound (bootstrap on Σ Z³).
    final_mixed_z, asum_mixed_z
  Lean 4 core plus ns/YoungCubic2.
-/
import ns.YoungCubic2

namespace AsumMixedZ
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal AsumCubic AsumZb YoungCubic

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem final_mixed_z (m a b C D ν h Zn Z0 A0 S1 SA ST SZ : R) (hm : O.nn m) (hh : O.nn h) (hb : O.nn b)
    (hS1 : O.nn S1)
    (tel : Le K O.toCone (K.add (K.mul ν Zn) (K.mul (K.mul h (K.mul ν ν)) S1)) (K.add (K.mul ν Z0) (K.mul h ST)))
    (hy : Le K O.toCone (K.mul m ST) (K.add (K.add (K.mul a S1) (K.mul b SA)) (K.mul C SZ)))
    (hsh : Le K O.toCone SA (K.add A0 S1)) (hD : Le K O.toCone (K.add D (K.add a b)) (K.mul m (K.mul ν ν))) :
    Le K O.toCone (K.add (K.mul m (K.mul ν Zn)) (K.mul h (K.mul D S1)))
      (K.add (K.add (K.mul m (K.mul ν Z0)) (K.mul h (K.mul b A0))) (K.mul h (K.mul C SZ))) := by
  have a1 := le_mul_nn K O.toCone m _ _ hm tel
  have a2 := le_mul_nn K O.toCone h _ _ hh hy
  have a3 := le_mul_nn K O.toCone (K.mul h b) _ _ (O.nn_mul _ _ hh hb) hsh
  have a4 := le_mul_nn K O.toCone (K.mul h S1) _ _ (O.nn_mul _ _ hh hS1) hD
  have a4' := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul m (K.mul ν Zn))) a4
  have b2 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul m (K.mul ν Z0))) a2
  have b3 := le_add' K O.toCone _ _ _ _
    (le_refl' K O.toCone (K.add (K.add (K.mul m (K.mul ν Z0)) (K.mul h (K.mul a S1))) (K.mul h (K.mul C SZ)))) a3
  refine add_cancel K O _ (K.add (K.mul h (K.mul a S1)) (K.mul h (K.mul b S1))) _ ?_
  exact le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
    (le_trans' K O.toCone _ _ _ a4' (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (le_trans' K O.toCone _ _ _ a1
      (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) (le_trans' K O.toCone _ _ _ b2
        (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) (le_trans' K O.toCone _ _ _ b3
          (le_of_eq3 K O _ _ (by lib_ring)))))))))

/-- **m·ν·Z_n + h·D·Σ A_{t+1} ≤ m·ν·Z_0 + h·b·A_0 + h·C·Σ Z_t³.** -/
theorem asum_mixed_z (ν h m a b C D : R) (Z A T : Nat → R) (hh : O.nn h) (hm : O.nn m) (hb : O.nn b)
    (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul h (T t))))
    (hmix : ∀ t, Le K O.toCone (K.mul m (T t))
      (K.add (K.add (K.mul a (A (t + 1))) (K.mul b (A t))) (K.mul C (K.mul (Z t) (K.mul (Z t) (Z t))))))
    (hD : Le K O.toCone (K.add D (K.add a b)) (K.mul m (K.mul ν ν))) (n : Nat) :
    Le K O.toCone (K.add (K.mul m (K.mul ν (Z n))) (K.mul h (K.mul D (sumN K (fun t => A (t + 1)) n))))
      (K.add (K.add (K.mul m (K.mul ν (Z 0))) (K.mul h (K.mul b (A 0))))
        (K.mul h (K.mul C (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n)))) :=
  final_mixed_z K O m a b C D ν h (Z n) (Z 0) (A 0) _ _ _ _ hm hh hb
    (sum_nn K O (fun t => A (t + 1)) (fun t => hA (t + 1)) n)
    (asum_tel K O ν h Z A T step n) (YoungCubic2.sum_mixed K O m a b C A Z T n (fun t _ => hmix t))
    (sum_shift_le K O A hA n) hD

end Ring

end AsumMixedZ

#print axioms AsumMixedZ.final_mixed_z
#print axioms AsumMixedZ.asum_mixed_z
