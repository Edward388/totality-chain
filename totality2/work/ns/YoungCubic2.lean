/-
  ns/YoungCubic2.lean — T37 (goal G859c2-s3k, piece c2): the time sum of the explicit enstrophy step when the
  nonlinear term is bounded at two times, over an ordered ring. With the step Q_{t+1} ≤ νZ_t + h·T_t
  (Q = νZ + hν²A, ns/TriStep) and the mixed Young bound (ns/YoungMixed)
      m·T_t ≤ a·A_{t+1} + b·A_t + C·Z_t³,
  and D + a + b ≤ m·ν² (the dissipation beats both absorbed terms), one gets
      h·D·Σ_{t<n} A_{t+1} ≤ m·ν·Z_0 + h·b·A_0 + h·C·Σ_{t<n} Z_t³.
    sum_mixed, final_mixed, asum_mixed
  Lean 4 core plus ns/YoungCubic.
-/
import ns.YoungCubic

namespace YoungCubic2
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal AsumCubic AsumZb YoungCubic

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sum_mixed (m a b C : R) (A Z T : Nat → R) :
    ∀ n, (∀ t, t < n → Le K O.toCone (K.mul m (T t))
        (K.add (K.add (K.mul a (A (t + 1))) (K.mul b (A t))) (K.mul C (K.mul (Z t) (K.mul (Z t) (Z t)))))) →
      Le K O.toCone (K.mul m (sumN K T n))
        (K.add (K.add (K.mul a (sumN K (fun t => A (t + 1)) n)) (K.mul b (sumN K A n)))
          (K.mul C (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n)))
  | 0, _ => ⟨K.zero, O.nn_zero, by
      show K.add (K.mul m K.zero) K.zero = K.add (K.add (K.mul a K.zero) (K.mul b K.zero)) (K.mul C K.zero)
      lib_ring⟩
  | n + 1, h => by
    have ih := sum_mixed m a b C A Z T n (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have s := le_add' K O.toCone _ _ _ _ ih (h n (Nat.lt_succ_self n))
    refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_) (le_trans' K O.toCone _ _ _ s (le_of_eq3 K O _ _ ?_))
    · show K.mul m (K.add (sumN K T n) (T n)) = K.add (K.mul m (sumN K T n)) (K.mul m (T n))
      lib_ring
    · show K.add (K.add (K.add (K.mul a (sumN K (fun t => A (t + 1)) n)) (K.mul b (sumN K A n)))
            (K.mul C (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n)))
          (K.add (K.add (K.mul a (A (n + 1))) (K.mul b (A n))) (K.mul C (K.mul (Z n) (K.mul (Z n) (Z n)))))
        = K.add (K.add (K.mul a (K.add (sumN K (fun t => A (t + 1)) n) (A (n + 1)))) (K.mul b (K.add (sumN K A n) (A n))))
          (K.mul C (K.add (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n) (K.mul (Z n) (K.mul (Z n) (Z n)))))
      lib_ring

/-- The closing algebra with all sums as plain variables. -/
theorem final_mixed (m a b C D ν h Zn Z0 A0 S1 SA ST SZ : R) (hm : O.nn m) (hh : O.nn h) (hb : O.nn b) (hν : O.nn ν)
    (hZn : O.nn Zn) (hS1 : O.nn S1)
    (tel : Le K O.toCone (K.add (K.mul ν Zn) (K.mul (K.mul h (K.mul ν ν)) S1)) (K.add (K.mul ν Z0) (K.mul h ST)))
    (hy : Le K O.toCone (K.mul m ST) (K.add (K.add (K.mul a S1) (K.mul b SA)) (K.mul C SZ)))
    (hsh : Le K O.toCone SA (K.add A0 S1)) (hD : Le K O.toCone (K.add D (K.add a b)) (K.mul m (K.mul ν ν))) :
    Le K O.toCone (K.mul h (K.mul D S1))
      (K.add (K.add (K.mul m (K.mul ν Z0)) (K.mul h (K.mul b A0))) (K.mul h (K.mul C SZ))) := by
  have a1 := le_mul_nn K O.toCone m _ _ hm tel
  have a2 := le_mul_nn K O.toCone h _ _ hh hy
  have a3 := le_mul_nn K O.toCone (K.mul h b) _ _ (O.nn_mul _ _ hh hb) hsh
  have a4 := le_mul_nn K O.toCone (K.mul h S1) _ _ (O.nn_mul _ _ hh hS1) hD
  have hmZ : O.nn (K.mul m (K.mul ν Zn)) := O.nn_mul _ _ hm (O.nn_mul _ _ hν hZn)
  -- h S1 (D + a + b) ≤ m hν² S1 ≤ m(νZn + hν²S1) ≤ m(νZ0 + h ST)
  have c0 : Le K O.toCone (K.mul (K.mul h S1) (K.mul m (K.mul ν ν)))
      (K.mul m (K.add (K.mul ν Zn) (K.mul (K.mul h (K.mul ν ν)) S1))) :=
    ⟨K.mul m (K.mul ν Zn), hmZ, by lib_ring⟩
  have b2 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul m (K.mul ν Z0))) a2
  have b3 := le_add' K O.toCone _ _ _ _
    (le_refl' K O.toCone (K.add (K.add (K.mul m (K.mul ν Z0)) (K.mul h (K.mul a S1))) (K.mul h (K.mul C SZ)))) a3
  refine add_cancel K O _ (K.add (K.mul h (K.mul a S1)) (K.mul h (K.mul b S1))) _ ?_
  exact le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
    (le_trans' K O.toCone _ _ _ a4 (le_trans' K O.toCone _ _ _ c0 (le_trans' K O.toCone _ _ _ a1
      (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) (le_trans' K O.toCone _ _ _ b2
        (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) (le_trans' K O.toCone _ _ _ b3
          (le_of_eq3 K O _ _ (by lib_ring)))))))))

/-- **Σ A_{t+1} from h·Σ Z³ when the nonlinear term is bounded at both times.** -/
theorem asum_mixed (ν h m a b C D : R) (Z A T : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hm : O.nn m) (hb : O.nn b)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul h (T t))))
    (hmix : ∀ t, Le K O.toCone (K.mul m (T t))
      (K.add (K.add (K.mul a (A (t + 1))) (K.mul b (A t))) (K.mul C (K.mul (Z t) (K.mul (Z t) (Z t))))))
    (hD : Le K O.toCone (K.add D (K.add a b)) (K.mul m (K.mul ν ν))) (n : Nat) :
    Le K O.toCone (K.mul h (K.mul D (sumN K (fun t => A (t + 1)) n)))
      (K.add (K.add (K.mul m (K.mul ν (Z 0))) (K.mul h (K.mul b (A 0))))
        (K.mul h (K.mul C (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n)))) :=
  final_mixed K O m a b C D ν h (Z n) (Z 0) (A 0) _ _ _ _ hm hh hb hν (hZ n)
    (sum_nn K O (fun t => A (t + 1)) (fun t => hA (t + 1)) n)
    (asum_tel K O ν h Z A T step n) (sum_mixed K O m a b C A Z T n (fun t _ => hmix t))
    (sum_shift_le K O A hA n) hD

end Ring

end YoungCubic2

#print axioms YoungCubic2.sum_mixed
#print axioms YoungCubic2.final_mixed
#print axioms YoungCubic2.asum_mixed
