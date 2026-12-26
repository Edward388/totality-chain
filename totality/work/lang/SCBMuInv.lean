/-
  lang/SCBMuInv — SC_MAP step S11-B5t: the eigenvalue on the strings of the decomposition and the inverse clause of
  hstr. With kt k t = k + 2t (kt_eq) the eigenvalue of X = Λ L + L Λ on L^t p_t (lang/SCBStrEig.str_eig) is
  μ_t = 2t(t + k + 1) + k = SCBCasEig.muC k t (str_mu, via SCBCasStr.cas_lo), so distinct strings have distinct,
  invertibly separated eigenvalues (SCBCasEig.invC_spec). If every positive integer is invertible (InvNat) and
  s ≤ k, the scalar c_0 ⋯ c_(s−1) of Λ^s L^s p = (c_0 ⋯ c_(s−1)) p is invertible (prod_inv): each c_r = (r + 1)(k − r)
  is a product of positive integers (le_split, add_succ_swap, diff_ofN).
    add2_shift, kt_eq, str_mu, le_split, add_succ_swap, diff_ofN, prod_inv
  Lean 4 core plus lang/SCBStrEig; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBStrEig

namespace SCBMuInv

open DetChain LibRing SCBLag SCBStringR SCBLefDecR SCBPrimKillR SCBHornerR SCBCasStr SCBStrEig
open SCBEig (ofN ofN_add Inv1 InvNat inv_one inv_mul)
open SCBCasEig (muC)

theorem add2_shift (k : Nat) : ∀ n, (k + 2) + n = k + (n + 2)
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (add2_shift k n)

/-- **kt k t = k + 2t.** -/
theorem kt_eq : ∀ t k, kt k t = k + 2 * t
  | 0, _ => rfl
  | t + 1, k => (kt_eq t (k + 2)).trans (add2_shift k (2 * t))

theorem le_split {a b : Nat} (h : a ≤ b) : Exists fun j : Nat => b = a + j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨j + 1, congrArg Nat.succ hj⟩

theorem add_succ_swap (r : Nat) : ∀ j, (r + 1) + j = r + (j + 1)
  | 0 => rfl
  | j + 1 => congrArg Nat.succ (add_succ_swap r j)

section
variable {R : Type} (K : CRing R)

/-- **the eigenvalue of X on L^t p_t is μ_t = 2t(t + k + 1) + k.** -/
theorem str_mu (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (ps : List (Nat → R)) (m k : Nat) (hN : m + k = N) (hg : GoodR K wt L m k ps) (hk : KGoodR K Λ m k ps)
    (t : Nat) (ht : t + t ≤ m) (i : Nat) :
    casX K L Λ (itR L t (pt K ps t)) i = K.mul (muC K k t) (itR L t (pt K ps t) i) := by
  have h := str_eig K wt N L Λ hL hΛ hLw hc ps m k hN hg hk t ht i
  rw [kt_eq t k, cas_lo K k t] at h
  exact h

/-- ofN k − ofN r = ofN (j + 1) when k = (r + 1) + j. -/
theorem diff_ofN (r j : Nat) : K.add (ofN K ((r + 1) + j)) (K.neg (ofN K r)) = ofN K (j + 1) := by
  rw [add_succ_swap r j, ofN_add K r (j + 1)]
  lib_ring

/-- **c_0 ⋯ c_(s−1) is invertible for s ≤ k.** -/
theorem prod_inv (hI : InvNat K) (k : Nat) : ∀ s, s ≤ k → Inv1 K (prodR K k s)
  | 0, _ => inv_one K
  | r + 1, h => by
    obtain ⟨j, hj⟩ := le_split h
    have hd : Inv1 K (K.add (ofN K k) (K.neg (ofN K r))) := by
      rw [hj, diff_ofN K r j]
      exact hI j
    exact inv_mul K _ _ (inv_mul K _ _ (hI r) hd) (prod_inv hI k r (Nat.le_of_succ_le h))

end

end SCBMuInv

#print axioms SCBMuInv.add2_shift
#print axioms SCBMuInv.kt_eq
#print axioms SCBMuInv.le_split
#print axioms SCBMuInv.add_succ_swap
#print axioms SCBMuInv.str_mu
#print axioms SCBMuInv.diff_ofN
#print axioms SCBMuInv.prod_inv
