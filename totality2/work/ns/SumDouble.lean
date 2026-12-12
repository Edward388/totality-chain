/-
  ns/SumDouble.lean — T37 (goal G859c2-s6g): the doubling time for a summed inequality (the form of TriProj.tri_zP,
  Z_n ≤ Z_0 + Σ_{t<n} hC·Z_t³ up to constants), over an ordered ring. If Y_n ≤ Y_0 + Σ_{t<n} D_t for every n,
  D_t ≤ D whenever Y_t ≤ 2λ, Y_0 ≤ λ and m·D ≤ λ, then
    sum_bound   (∀ s < n, Y_s ≤ 2λ) ⇒ Σ_{t<n} D_t ≤ n·D
    sum_double  Y_t ≤ 2λ for every t ≤ m.
  Lean 4 core plus ns/RiccatiDouble.
-/
import ns.RiccatiDouble

namespace SumDouble
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sum_bound (lam D : R) (Y Dt : Nat → R)
    (hD : ∀ t, Le K O.toCone (Y t) (K.add lam lam) → Le K O.toCone (Dt t) D) :
    ∀ n, (∀ s, s < n → Le K O.toCone (Y s) (K.add lam lam)) →
      Le K O.toCone (sumN K Dt n) (K.mul (castN K n) D)
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.mul K.zero D; lib_ring⟩
  | n + 1, hy => by
    have ih := sum_bound lam D Y Dt hD n (fun s hs => hy s (Nat.lt_succ_of_lt hs))
    have a := le_add' K O.toCone _ _ _ _ ih (hD n (hy n (Nat.lt_succ_self n)))
    refine le_trans' K O.toCone _ _ _ a ⟨K.zero, O.nn_zero, ?_⟩
    show _ = K.mul (K.add K.one (castN K n)) D
    generalize castN K n = c
    lib_ring

/-- **Doubling time for a summed inequality**: every Y_s with s < t ≤ m + 1 is ≤ 2λ. -/
theorem sum_double (lam D : R) (Y Dt : Nat → R) (m : Nat) (hDn : O.nn D) (hlam : O.nn lam)
    (hsum : ∀ n, Le K O.toCone (Y n) (K.add (Y 0) (sumN K Dt n)))
    (hD : ∀ t, Le K O.toCone (Y t) (K.add lam lam) → Le K O.toCone (Dt t) D)
    (h0 : Le K O.toCone (Y 0) lam) (hm : Le K O.toCone (K.mul (castN K m) D) lam) :
    ∀ t, t ≤ m + 1 → ∀ s, s < t → Le K O.toCone (Y s) (K.add lam lam)
  | 0, _, s, hs => absurd hs (Nat.not_lt_zero s)
  | t + 1, ht, s, hs => by
    have ih := sum_double lam D Y Dt m hDn hlam hsum hD h0 hm t (Nat.le_of_succ_le ht)
    cases Nat.lt_or_ge s t with
    | inl hlt => exact ih s hlt
    | inr hge =>
      have e : s = t := Nat.le_antisymm (Nat.le_of_lt_succ hs) hge
      rw [e]
      have sb := sum_bound K O lam D Y Dt hD t ih
      exact le_trans' K O.toCone _ _ _ (hsum t)
        (le_add' K O.toCone _ _ _ _ h0 (le_trans' K O.toCone _ _ _ sb
          (le_trans' K O.toCone _ _ _ (RiccatiDouble.cast_mono K O D hDn t m (Nat.le_of_succ_le_succ ht)) hm)))

end Gen
end SumDouble

#print axioms SumDouble.sum_bound
#print axioms SumDouble.sum_double
