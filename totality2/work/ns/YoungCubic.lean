/-
  ns/YoungCubic.lean — T37 (goal G859c2-s3j, Prodi–Serrin form): absorbing a cubic term of Ladyzhenskaya type.
  If the nonlinear term of the enstrophy step satisfies T⁴ ≤ K·Z³·A³ (the 3D interpolation bound
  T ≤ C·Z^{3/4}A^{3/4}, raised to the fourth power), then for every μ ≥ 0
      μ³·T ≤ μ³·(μ·A) + K·Z³                                   (young43, Young's inequality with exponents 4, 4/3)
  and, for the step Q_{t+1} ≤ ν·Z_t + h·T_t with 2μ ≤ ν² (any data, any truncation),
      μ³·h·ν²·Σ_{t<n} A_{t+1} ≤ μ³·(2ν·Z₀ + h·ν²·A₀) + 2h·K·Σ_{t<n} Z_t³.
  So the open bound G859c2-s3i follows from a bound on h·Σ Z_t³ (the enstrophy in L³ of time).
    cube_mono, young43, asum_tel, sum_le, sum_young, final_alg, asum_young
  Lean 4 core plus ns/AsumZb.
-/
import ns.AsumZb

namespace YoungCubic
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal AsumCubic AsumZb

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem cube_mono (a b : R) (ha : O.nn a) (hb : O.nn b) (h : Le K O.toCone a b) :
    Le K O.toCone (K.mul a (K.mul a a)) (K.mul b (K.mul b b)) := by
  have m1 := le_mul_nn K O.toCone a _ _ ha h
  have m2 := le_mul_nn K O.toCone b _ _ hb h
  have sq : Le K O.toCone (K.mul a a) (K.mul b b) :=
    le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) m2)
  have m3 := le_mul_nn K O.toCone a _ _ ha sq
  have m4 := le_mul_nn K O.toCone (K.mul b b) _ _ (O.nn_mul _ _ hb hb) h
  exact le_trans' K O.toCone _ _ _ m3 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
    (le_trans' K O.toCone _ _ _ m4 (le_of_eq3 K O _ _ (by lib_ring))))

/-- **Young's inequality for T⁴ ≤ K·Z³·A³.** -/
theorem young43 (μ Kc T A Z : R) (hμ : O.nn μ) (hK : O.nn Kc) (hT : O.nn T) (hA : O.nn A) (hZ : O.nn Z)
    (h4 : Le K O.toCone (K.mul T (K.mul T (K.mul T T))) (K.mul Kc (K.mul (K.mul Z (K.mul Z Z)) (K.mul A (K.mul A A))))) :
    Le K O.toCone (K.mul (K.mul μ (K.mul μ μ)) T)
      (K.add (K.mul (K.mul μ (K.mul μ μ)) (K.mul μ A)) (K.mul Kc (K.mul Z (K.mul Z Z)))) := by
  have hμ3 : O.nn (K.mul μ (K.mul μ μ)) := O.nn_mul _ _ hμ (O.nn_mul _ _ hμ hμ)
  have hZ3 : O.nn (K.mul Z (K.mul Z Z)) := O.nn_mul _ _ hZ (O.nn_mul _ _ hZ hZ)
  have hKZ : O.nn (K.mul Kc (K.mul Z (K.mul Z Z))) := O.nn_mul _ _ hK hZ3
  have hμA : O.nn (K.mul (K.mul μ (K.mul μ μ)) (K.mul μ A)) := O.nn_mul _ _ hμ3 (O.nn_mul _ _ hμ hA)
  have hT3 : O.nn (K.mul T (K.mul T T)) := O.nn_mul _ _ hT (O.nn_mul _ _ hT hT)
  -- from μ³T ≤ KZ³ the conclusion follows
  have fin : Le K O.toCone (K.mul (K.mul μ (K.mul μ μ)) T) (K.mul Kc (K.mul Z (K.mul Z Z))) →
      Le K O.toCone (K.mul (K.mul μ (K.mul μ μ)) T)
        (K.add (K.mul (K.mul μ (K.mul μ μ)) (K.mul μ A)) (K.mul Kc (K.mul Z (K.mul Z Z)))) := fun h =>
    le_trans' K O.toCone _ _ _ h ⟨K.mul (K.mul μ (K.mul μ μ)) (K.mul μ A), hμA, by lib_ring⟩
  cases O.total T (K.mul μ A) with
  | inl h1 =>
    exact le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ hμ3 h1)
      ⟨K.mul Kc (K.mul Z (K.mul Z Z)), hKZ, rfl⟩
  | inr h2 =>
    have c3 := cube_mono K O _ _ (O.nn_mul _ _ hμ hA) hT h2
    have m1 := le_mul_nn K O.toCone (K.mul μ (K.mul μ μ)) _ _ hμ3 h4
    have m2 := le_mul_nn K O.toCone (K.mul Kc (K.mul Z (K.mul Z Z))) _ _ hKZ c3
    -- T³·(μ³T) ≤ T³·(KZ³)
    have P : Le K O.toCone (K.mul (K.mul T (K.mul T T)) (K.mul (K.mul μ (K.mul μ μ)) T))
        (K.mul (K.mul T (K.mul T T)) (K.mul Kc (K.mul Z (K.mul Z Z)))) :=
      le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
        (le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
          (le_trans' K O.toCone _ _ _ m2 (le_of_eq3 K O _ _ (by lib_ring)))))
    cases O.total (K.mul (K.mul μ (K.mul μ μ)) T) (K.mul Kc (K.mul Z (K.mul Z Z))) with
    | inl h3 => exact fin h3
    | inr h3 =>
      have P2 := le_mul_nn K O.toCone (K.mul T (K.mul T T)) _ _ hT3 h3
      have e := O.antisym _ _ P P2
      have z : K.mul (K.mul T (K.mul T T))
          (K.add (K.mul (K.mul μ (K.mul μ μ)) T) (K.neg (K.mul Kc (K.mul Z (K.mul Z Z))))) = K.zero := by
        have : K.mul (K.mul T (K.mul T T))
            (K.add (K.mul (K.mul μ (K.mul μ μ)) T) (K.neg (K.mul Kc (K.mul Z (K.mul Z Z)))))
            = K.add (K.mul (K.mul T (K.mul T T)) (K.mul (K.mul μ (K.mul μ μ)) T))
              (K.neg (K.mul (K.mul T (K.mul T T)) (K.mul Kc (K.mul Z (K.mul Z Z))))) := by lib_ring
        rw [this, e]; lib_ring
      cases O.noZD _ _ z with
      | inr hd =>
        apply fin
        refine le_of_eq3 K O _ _ ?_
        calc K.mul (K.mul μ (K.mul μ μ)) T
            = K.add (K.add (K.mul (K.mul μ (K.mul μ μ)) T) (K.neg (K.mul Kc (K.mul Z (K.mul Z Z)))))
                (K.mul Kc (K.mul Z (K.mul Z Z))) := by lib_ring
          _ = K.mul Kc (K.mul Z (K.mul Z Z)) := by rw [hd]; lib_ring
      | inl h0 =>
        have hT0 : T = K.zero := by
          cases O.noZD _ _ h0 with
          | inl t0 => exact t0
          | inr t1 =>
            cases O.noZD _ _ t1 with
            | inl t0 => exact t0
            | inr t0 => exact t0
        apply fin
        exact ⟨K.mul Kc (K.mul Z (K.mul Z Z)), hKZ, by rw [hT0]; lib_ring⟩

/-- The telescoped step with a general nonlinear term T_t. -/
theorem asum_tel (ν h : R) (Z A T : Nat → R)
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul h (T t)))) :
    ∀ n, Le K O.toCone (K.add (K.mul ν (Z n)) (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))
      (K.add (K.mul ν (Z 0)) (K.mul h (sumN K T n)))
  | 0 => ⟨K.zero, O.nn_zero, by
      show K.add (K.add (K.mul ν (Z 0)) (K.mul (K.mul h (K.mul ν ν)) K.zero)) K.zero
        = K.add (K.mul ν (Z 0)) (K.mul h K.zero)
      lib_ring⟩
  | n + 1 => by
    have ih := asum_tel ν h Z A T step n
    have s := le_add' K O.toCone _ _ _ _ (step n)
      (le_refl' K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))
    have s2 := le_add' K O.toCone _ _ _ _ ih (le_refl' K O.toCone (K.mul h (T n)))
    refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_)
      (le_trans' K O.toCone _ _ _ s (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_)
        (le_trans' K O.toCone _ _ _ s2 (le_of_eq3 K O _ _ ?_))))
    · show K.add (K.mul ν (Z (n + 1))) (K.mul (K.mul h (K.mul ν ν)) (K.add (sumN K (fun t => A (t + 1)) n) (A (n + 1))))
        = K.add (K.add (K.mul ν (Z (n + 1))) (K.mul (K.mul h (K.mul ν ν)) (A (n + 1))))
            (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n))
      lib_ring
    · lib_ring
    · show K.add (K.add (K.mul ν (Z 0)) (K.mul h (sumN K T n))) (K.mul h (T n))
        = K.add (K.mul ν (Z 0)) (K.mul h (K.add (sumN K T n) (T n)))
      lib_ring

/-- Summing a per-step inequality between linear expressions. -/
theorem sum_young (m Kc : R) (A Z T : Nat → R) :
    ∀ n, (∀ t, t < n → Le K O.toCone (K.mul m (T t)) (K.add (K.mul m (A t)) (K.mul Kc (K.mul (Z t) (K.mul (Z t) (Z t)))))) →
      Le K O.toCone (K.mul m (sumN K T n))
        (K.add (K.mul m (sumN K A n)) (K.mul Kc (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n)))
  | 0, _ => ⟨K.zero, O.nn_zero, by
      show K.add (K.mul m K.zero) K.zero = K.add (K.mul m K.zero) (K.mul Kc K.zero)
      lib_ring⟩
  | n + 1, h => by
    have ih := sum_young m Kc A Z T n (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have s := le_add' K O.toCone _ _ _ _ ih (h n (Nat.lt_succ_self n))
    refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_) (le_trans' K O.toCone _ _ _ s (le_of_eq3 K O _ _ ?_))
    · show K.mul m (K.add (sumN K T n) (T n)) = K.add (K.mul m (sumN K T n)) (K.mul m (T n))
      lib_ring
    · show K.add (K.add (K.mul m (sumN K A n)) (K.mul Kc (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n)))
          (K.add (K.mul m (A n)) (K.mul Kc (K.mul (Z n) (K.mul (Z n) (Z n)))))
        = K.add (K.mul m (K.add (sumN K A n) (A n)))
          (K.mul Kc (K.add (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n) (K.mul (Z n) (K.mul (Z n) (Z n)))))
      lib_ring

/-- The closing algebra with all sums as plain variables. -/
theorem final_alg (μ3 μ ν h Kc Zn Z0 A0 S1 SA ST SZ : R) (hμ3 : O.nn μ3) (hh : O.nn h) (hν : O.nn ν)
    (hZn : O.nn Zn) (hSA : O.nn SA)
    (tel : Le K O.toCone (K.add (K.mul ν Zn) (K.mul (K.mul h (K.mul ν ν)) S1)) (K.add (K.mul ν Z0) (K.mul h ST)))
    (hy : Le K O.toCone (K.mul μ3 ST) (K.add (K.mul μ3 (K.mul μ SA)) (K.mul Kc SZ)))
    (hsh : Le K O.toCone SA (K.add A0 S1)) (hμ : Le K O.toCone (K.add μ μ) (K.mul ν ν)) :
    Le K O.toCone (K.mul μ3 (K.mul (K.mul h (K.mul ν ν)) S1))
      (K.add (K.mul μ3 (K.add (K.mul (K.add ν ν) Z0) (K.mul (K.mul h (K.mul ν ν)) A0))) (K.mul (K.add h h) (K.mul Kc SZ))) := by
  have a1 := le_mul_nn K O.toCone μ3 _ _ hμ3 tel
  have a2 := le_mul_nn K O.toCone h _ _ hh hy
  have a3 := le_mul_nn K O.toCone (K.mul h (K.mul μ3 SA)) _ _ (O.nn_mul _ _ hh (O.nn_mul _ _ hμ3 hSA)) hμ
  have a4 := le_mul_nn K O.toCone (K.mul h (K.mul μ3 (K.mul ν ν))) _ _
    (O.nn_mul _ _ hh (O.nn_mul _ _ hμ3 (O.nn_mul _ _ hν hν))) hsh
  have b1 := le_add' K O.toCone _ _ _ _ a1 a1
  have b2 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul μ3 (K.mul (K.add ν ν) Z0))) (le_add' K O.toCone _ _ _ _ a2 a2)
  have b3 := le_add' K O.toCone _ _ _ _
    (le_refl' K O.toCone (K.add (K.mul μ3 (K.mul (K.add ν ν) Z0)) (K.mul (K.add h h) (K.mul Kc SZ)))) a3
  have b4 := le_add' K O.toCone _ _ _ _
    (le_refl' K O.toCone (K.add (K.mul μ3 (K.mul (K.add ν ν) Z0)) (K.mul (K.add h h) (K.mul Kc SZ)))) a4
  have c1 := le_trans' K O.toCone _ _ _ b1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
    (le_trans' K O.toCone _ _ _ b2 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (le_trans' K O.toCone _ _ _ b3 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) b4)))))
  have hZn2 : O.nn (K.add (K.mul μ3 (K.mul ν Zn)) (K.mul μ3 (K.mul ν Zn))) :=
    O.nn_add _ _ (O.nn_mul _ _ hμ3 (O.nn_mul _ _ hν hZn)) (O.nn_mul _ _ hμ3 (O.nn_mul _ _ hν hZn))
  have c0 : Le K O.toCone
      (K.add (K.mul μ3 (K.mul (K.mul h (K.mul ν ν)) S1)) (K.mul μ3 (K.mul (K.mul h (K.mul ν ν)) S1)))
      (K.add (K.mul μ3 (K.add (K.mul ν Zn) (K.mul (K.mul h (K.mul ν ν)) S1)))
        (K.mul μ3 (K.add (K.mul ν Zn) (K.mul (K.mul h (K.mul ν ν)) S1)))) :=
    ⟨K.add (K.mul μ3 (K.mul ν Zn)) (K.mul μ3 (K.mul ν Zn)), hZn2, by lib_ring⟩
  refine add_cancel K O _ (K.mul μ3 (K.mul (K.mul h (K.mul ν ν)) S1)) _ ?_
  exact le_trans' K O.toCone _ _ _ c0 (le_trans' K O.toCone _ _ _ c1 (le_of_eq3 K O _ _ (by lib_ring)))

/-- **Σ A from h·Σ Z³ for a Ladyzhenskaya-type nonlinear term.** -/
theorem asum_young (ν h μ Kc : R) (Z A T : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hμ0 : O.nn μ) (hK : O.nn Kc)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hT : ∀ t, O.nn (T t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul h (T t))))
    (h4 : ∀ t, Le K O.toCone (K.mul (T t) (K.mul (T t) (K.mul (T t) (T t))))
      (K.mul Kc (K.mul (K.mul (Z t) (K.mul (Z t) (Z t))) (K.mul (A t) (K.mul (A t) (A t))))))
    (hμ : Le K O.toCone (K.add μ μ) (K.mul ν ν)) (n : Nat) :
    Le K O.toCone (K.mul (K.mul μ (K.mul μ μ)) (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))
      (K.add (K.mul (K.mul μ (K.mul μ μ)) (K.add (K.mul (K.add ν ν) (Z 0)) (K.mul (K.mul h (K.mul ν ν)) (A 0))))
        (K.mul (K.add h h) (K.mul Kc (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n)))) := by
  have hy0 := sum_young K O (K.mul μ (K.mul μ μ)) Kc (fun t => K.mul μ (A t)) Z T n
    (fun t _ => young43 K O μ Kc (T t) (A t) (Z t) hμ0 hK (hT t) (hA t) (hZ t) (h4 t))
  have sm : ∀ k, sumN K (fun t => K.mul μ (A t)) k = K.mul μ (sumN K A k) := by
    intro k
    induction k with
    | zero => show K.zero = K.mul μ K.zero; lib_ring
    | succ k ih =>
      show K.add (sumN K (fun t => K.mul μ (A t)) k) (K.mul μ (A k)) = K.mul μ (K.add (sumN K A k) (A k))
      rw [ih]; lib_ring
  rw [sm n] at hy0
  exact final_alg K O _ μ ν h Kc (Z n) (Z 0) (A 0) _ _ _ _
    (O.nn_mul _ _ hμ0 (O.nn_mul _ _ hμ0 hμ0)) hh hν (hZ n) (sum_nn K O A hA n)
    (asum_tel K O ν h Z A T step n) hy0 (sum_shift_le K O A hA n) hμ

end Ring

end YoungCubic

#print axioms YoungCubic.cube_mono
#print axioms YoungCubic.young43
#print axioms YoungCubic.asum_tel
#print axioms YoungCubic.sum_young
#print axioms YoungCubic.final_alg
#print axioms YoungCubic.asum_young
