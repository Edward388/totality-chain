/-
  ym/AreaGeo — T27, cycle 54: the geometric tail of the area-law sum.
  In an ordered commutative ring, for s ≥ 0 with s + s ≤ 1:
      Σ_{A ∈ {0..M}, A ≥ m} s^A ≤ s^m + s^m      for every M, m.
    key        s^(k+1) + s^(k+1) ≤ s^k
    geo_zero   the sum vanishes when m > M
    geo_main   Σ + 2 s^(M+1) ≤ 2 s^m when m ≤ M + 1
    geo_tail   the bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.MinArea

namespace AreaGeo

open YMChain LinkIntegral GKS S2cFinal AnimalSum AnimalArea

section Main
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem two_mul (a s : R) : K.add (K.mul a s) (K.mul a s) = K.mul (K.add s s) a := by
  rw [← K.distrib, K.mul_comm]

theorem key (h1 : O.le K.zero K.one) (s : R) (hs : O.le K.zero s) (h2 : O.le (K.add s s) K.one) (k : Nat) :
    O.le (K.add (pwR K s (k + 1)) (pwR K s (k + 1))) (pwR K s k) := by
  show O.le (K.add (K.mul (pwR K s k) s) (K.mul (pwR K s k) s)) (pwR K s k)
  rw [two_mul]
  have := O.mul_le_mul_right _ _ _ h2 (pw_nn K O h1 s hs k)
  rw [K.one_mul] at this
  exact this

theorem not_le_of_succ (k m : Nat) (h : k + 1 ≤ m) : ¬ m ≤ k := fun h' => Nat.lt_irrefl k (Nat.le_trans h h')

theorem geo_zero (s : R) : ∀ (M m : Nat), M + 1 ≤ m → sumK K (gA K m s) (rangeL M) = K.zero
  | 0, m, h => by
    show K.add (if m ≤ 0 then pwR K s 0 else K.zero) K.zero = K.zero
    rw [FiniteRecChain.ite_neg' _ _ (not_le_of_succ 0 m h), K.zero_add]
  | M + 1, m, h => by
    show K.add (if m ≤ M + 1 then pwR K s (M + 1) else K.zero) (sumK K (gA K m s) (rangeL M)) = K.zero
    rw [FiniteRecChain.ite_neg' _ _ (not_le_of_succ (M + 1) m h), K.zero_add]
    exact geo_zero s M m (Nat.le_of_succ_le h)

theorem geo_main (h1 : O.le K.zero K.one) (s : R) (hs : O.le K.zero s) (h2 : O.le (K.add s s) K.one) :
    ∀ (M m : Nat), m ≤ M + 1 →
      O.le (K.add (sumK K (gA K m s) (rangeL M)) (K.add (pwR K s (M + 1)) (pwR K s (M + 1)))) (K.add (pwR K s m) (pwR K s m))
  | 0, m, h => by
    rcases le_succ_cases m 0 h with e | e
    · rw [e]
      show O.le (K.add (K.add (if 1 ≤ 0 then pwR K s 0 else K.zero) K.zero) _) _
      rw [FiniteRecChain.ite_neg' _ _ (not_le_of_succ 0 1 (Nat.le_refl 1)), K.zero_add, K.zero_add]
      exact O.le_refl _
    · have em : m = 0 := Nat.le_antisymm e (Nat.zero_le m)
      rw [em]
      show O.le (K.add (K.add (if 0 ≤ 0 then pwR K s 0 else K.zero) K.zero) _) _
      rw [FiniteRecChain.ite_pos' _ _ (Nat.le_refl 0), DetChain.add_zero' K]
      exact O.add_le_add _ _ _ _ (O.le_refl _) (key K O h1 s hs h2 0)
  | M + 1, m, h => by
    rcases le_succ_cases m (M + 1) h with e | e
    · rw [e]
      show O.le (K.add (K.add (if M + 2 ≤ M + 1 then pwR K s (M + 1) else K.zero) (sumK K (gA K (M + 2) s) (rangeL M))) _) _
      rw [FiniteRecChain.ite_neg' _ _ (not_le_of_succ (M + 1) (M + 2) (Nat.le_refl _)), K.zero_add,
        geo_zero K s M (M + 2) (Nat.le_succ _), K.zero_add]
      exact O.le_refl _
    · show O.le (K.add (K.add (if m ≤ M + 1 then pwR K s (M + 1) else K.zero) (sumK K (gA K m s) (rangeL M))) _) _
      rw [FiniteRecChain.ite_pos' _ _ e]
      have ih := geo_main h1 s hs h2 M m e
      have k1 := key K O h1 s hs h2 (M + 1)
      generalize sumK K (gA K m s) (rangeL M) = X at ih ⊢
      generalize pwR K s (M + 1) = a at ih k1 ⊢
      generalize K.add (pwR K s (M + 1 + 1)) (pwR K s (M + 1 + 1)) = b at k1 ⊢
      have step := O.add_le_add _ _ _ _ (O.le_refl (K.add a X)) k1
      have e2 : K.add (K.add a X) a = K.add X (K.add a a) := by
        rw [K.add_comm a X, K.add_assoc]
      rw [e2] at step
      exact O.le_trans _ _ _ step ih

/-- **Geometric tail: Σ_{A ≤ M, A ≥ m} s^A ≤ 2 s^m for 0 ≤ s, 2s ≤ 1.** -/
theorem geo_tail (h1 : O.le K.zero K.one) (s : R) (hs : O.le K.zero s) (h2 : O.le (K.add s s) K.one) (M m : Nat) :
    O.le (sumK K (gA K m s) (rangeL M)) (K.add (pwR K s m) (pwR K s m)) := by
  rcases Nat.lt_or_ge M m with hlt | hge
  · rw [geo_zero K s M m hlt]
    have p := pw_nn K O h1 s hs m
    have := O.add_le_add _ _ _ _ p p
    rw [K.zero_add] at this; exact this
  · have hm := geo_main K O h1 s hs h2 M m (Nat.le_succ_of_le hge)
    have p := pw_nn K O h1 s hs (M + 1)
    have p2 := O.add_le_add _ _ _ _ p p
    rw [K.zero_add] at p2
    have := O.add_le_add _ _ _ _ (O.le_refl (sumK K (gA K m s) (rangeL M))) p2
    rw [DetChain.add_zero' K] at this
    exact O.le_trans _ _ _ this hm

end Main

end AreaGeo

#print axioms AreaGeo.two_mul
#print axioms AreaGeo.key
#print axioms AreaGeo.not_le_of_succ
#print axioms AreaGeo.geo_zero
#print axioms AreaGeo.geo_main
#print axioms AreaGeo.geo_tail
