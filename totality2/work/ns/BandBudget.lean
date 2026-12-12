/-
  ns/BandBudget.lean — T37 (goal G859c2-s6g): the budget on a Fourier band, assembled from QBand, ReturnCheb and
  QReturn. On the band (A_t ≤ N₂Z_t) Q ≤ c_B·Z with c_B = ν + hν²N₂; the energy bound gives a step with Z ≤ λ_Z in
  every window of length m (hνλ_Z·m > E), so Q returns below c_Bλ_Z ≤ λ, and QReturn gives the budget. The constant
  depends on N₂ (the band), so this is the cutoff-dependent budget, not budget_l4h1.
    band_budget   ν·Σ_{t<T} b_t ≤ 2C(2λ)·Σ_{t<T} hZ_t
  Lean 4 core plus ns/QBand, ns/ReturnCheb.
-/
import ns.QBand
import ns.ReturnCheb

namespace BandBudget
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge CondEnstP

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem band_ret (ν h N2 lamZ lam E : R) (Z A : Nat → R) (s : Nat → Bool) (m : Nat)
    (hν : O.nn ν) (hh : O.nn h) (hN2 : O.nn N2) (hZ : ∀ t, O.nn (Z t))
    (hband : ∀ t, Le K O.toCone (A t) (K.mul N2 (Z t)))
    (hs : ∀ t, s t = true → Le K O.toCone lamZ (Z t)) (hf : ∀ t, s t = false → Le K O.toCone (Z t) lamZ)
    (hE : ∀ a, Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun i => Z (a + i)) m)) E)
    (hgap : ¬ Le K O.toCone (K.mul (K.mul h ν) (K.mul lamZ (castN K m))) E)
    (hcl : Le K O.toCone (K.mul (K.add ν (K.mul (K.mul h (K.mul ν ν)) N2)) lamZ) lam)
    (h0 : Le K O.toCone (EnstGlobal.Q K ν h Z A 0) lam) :
    ∀ t, ∃ u, u ≤ t ∧ t ≤ u + m ∧ Le K O.toCone (EnstGlobal.Q K ν h Z A u) lam := fun t => by
  have hcB : O.nn (K.add ν (K.mul (K.mul h (K.mul ν ν)) N2)) :=
    O.nn_add _ _ hν (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hN2)
  cases Nat.lt_or_ge t m with
  | inl hlt => exact ⟨0, Nat.zero_le t, by rw [Nat.zero_add]; exact Nat.le_of_lt hlt, h0⟩
  | inr hge =>
    obtain ⟨k, hk⟩ := CondGlobalP.le_ex hge
    obtain ⟨i, hi, hz⟩ := ReturnCheb.ret_small K O s h ν lamZ E Z k m hh hν hZ hs hf (hE k) hgap
    refine ⟨k + i, ?_, ?_, ?_⟩
    · rw [hk, Nat.add_comm m k]; exact Nat.add_le_add_left (Nat.le_of_lt hi) k
    · rw [hk, Nat.add_comm m k]; exact Nat.add_le_add_right (Nat.le_add_right k i) m
    · exact le_trans' K O.toCone _ _ _ (QBand.q_band K O ν h N2 Z A (k + i) hh (hband (k + i)))
        (le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ hcB hz) hcl)

/-- **The budget on a band.** -/
theorem band_budget (ν h c C N2 lamZ lam E : R) (Z A : Nat → R) (s : Nat → Bool) (m : Nat)
    (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c) (hC : O.nn C) (hN2 : O.nn N2)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (EnstGlobal.Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (hm : Le K O.toCone (K.mul (castN K m) (K.mul c (K.mul (K.add lam lam) (K.add lam lam)))) (K.mul (K.mul ν (K.mul ν ν)) lam))
    (hband : ∀ t, Le K O.toCone (A t) (K.mul N2 (Z t)))
    (hs : ∀ t, s t = true → Le K O.toCone lamZ (Z t)) (hf : ∀ t, s t = false → Le K O.toCone (Z t) lamZ)
    (hE : ∀ a, Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun i => Z (a + i)) m)) E)
    (hgap : ¬ Le K O.toCone (K.mul (K.mul h ν) (K.mul lamZ (castN K m))) E)
    (hcl : Le K O.toCone (K.mul (K.add ν (K.mul (K.mul h (K.mul ν ν)) N2)) lamZ) lam)
    (h0 : Le K O.toCone (EnstGlobal.Q K ν h Z A 0) lam) (T : Nat) :
    Le K O.toCone (K.mul ν (sumN K (bE K h C Z) T))
      (K.mul (K.mul (K.add C C) (K.add lam lam)) (sumN K (fun t => K.mul h (Z t)) T)) :=
  QReturn.budget_ret K O ν h c C lam Z A hν hν0 hh hc hC hZ hA step m hm
    (band_ret K O ν h N2 lamZ lam E Z A s m hν hh hN2 hZ hband hs hf hE hgap hcl h0) T

end Gen
end BandBudget

#print axioms BandBudget.band_ret
#print axioms BandBudget.band_budget
