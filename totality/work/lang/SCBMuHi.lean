/-
  lang/SCBMuHi — SC_MAP step S11-B5v: the eigenvalue on the mirrored string vector (the d − i side of hstr). On a
  string L^r p (p primitive, Λ p = 0, parameter k) the operator X = Λ L + L Λ acts by c_r + c_(r−1) with
  c_r = (r + 1)(k − r) (lang/SCBCasStr.cas_string), and
      c_r + c_(r−1) = (r + 1)(k − r) + r (k − r + 1)                          (cas_val)
  For k = s + 2t the vectors L^t p and L^(s+t) p have the same eigenvalue μ_t = 2t(t + s + 1) + s (cas_hi; the
  low side is SCBCasStr.cas_lo). With L^a L^b p = L^(b+a) p (it_add) this gives, for the decomposition of
  lang/SCBShort with m + k = N and 2t ≤ m, the eigenvalue μ_t on L^k (L^t p_t) = L^(t+k) p_t (str_mu_hi): L^(d−i)
  with d − i = k carries the eigenvector L^t p_t of H^i to an eigenvector of H^(2d−i) with the same eigenvalue.
    cas_val, cas_hi, it_add, str_mu_hi
  Lean 4 core plus lang/SCBShort; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBShort

namespace SCBMuHi

open DetChain LibRing SCBLag SCBStringR SCBLefDecR SCBPrimKillR SCBHornerR SCBCasStr SCBStrEig SCBMuInv
open SCBEig (ofN ofN_add)
open SCBCasEig (muC)

section
variable {R : Type} (K : CRing R)

/-- **c_r + c_(r−1) = (r + 1)(k − r) + r (k − r + 1).** -/
theorem cas_val (k : Nat) : ∀ r, K.add (cE K r k) (cP K k r)
    = K.add (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r))))
        (K.mul (ofN K r) (K.add (K.add (ofN K k) (K.neg (ofN K r))) K.one))
  | 0 => by
    show K.add (K.mul (K.add K.zero K.one) (K.add (ofN K k) (K.neg K.zero))) K.zero
      = K.add (K.mul (K.add K.zero K.one) (K.add (ofN K k) (K.neg K.zero)))
          (K.mul K.zero (K.add (K.add (ofN K k) (K.neg K.zero)) K.one))
    lib_ring
  | r + 1 => by
    show K.add (K.mul (K.add (K.add (ofN K r) K.one) K.one) (K.add (ofN K k) (K.neg (K.add (ofN K r) K.one))))
        (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r))))
      = K.add (K.mul (K.add (K.add (ofN K r) K.one) K.one) (K.add (ofN K k) (K.neg (K.add (ofN K r) K.one))))
          (K.mul (K.add (ofN K r) K.one) (K.add (K.add (ofN K k) (K.neg (K.add (ofN K r) K.one))) K.one))
    lib_ring

/-- **for k = s + 2t the mirrored vector L^(s+t) p has eigenvalue μ_t = 2t(t + s + 1) + s.** -/
theorem cas_hi (s t : Nat) : K.add (cE K (s + t) (s + 2 * t)) (cP K (s + 2 * t) (s + t)) = muC K s t := by
  rw [cas_val K (s + 2 * t) (s + t), muC_form K s t, ofN_add K s t, ofN_add K s (2 * t), ofN_mul K 2 t, two_eq K]
  lib_ring

/-- **L^a (L^b p) = L^(b+a) p.** -/
theorem it_add (L : (Nat → R) → Nat → R) (hL : Lin1 K L) (p : Nat → R) (b : Nat) :
    ∀ a i, itR L a (itR L b p) i = itR L (b + a) p i
  | 0, _ => rfl
  | a + 1, i => hL.2.2 _ _ (it_add L hL p b a) i

/-- **the eigenvalue of X on L^(t+k) p_t is μ_t.** -/
theorem str_mu_hi (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (ps : List (Nat → R)) (m k : Nat) (hN : m + k = N) (hg : GoodR K wt L m k ps) (hk : KGoodR K Λ m k ps)
    (t : Nat) (ht : t + t ≤ m) (i : Nat) :
    casX K L Λ (itR L (k + t) (pt K ps t)) i = K.mul (muC K k t) (itR L (k + t) (pt K ps t) i) := by
  obtain ⟨m', hs, hh, hl⟩ := elem K wt L Λ hΛ t ps m k ht hg hk
  have hc' : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K (m' + kt k t)))) (v i) := by
    rw [hs, hN]
    exact hc
  have h := cas_string K wt m' (kt k t) L Λ hL hLw hc' (pt K ps t) hh hl (k + t) i
  rw [kt_eq t k, cas_hi K k t] at h
  exact h

end

end SCBMuHi

#print axioms SCBMuHi.cas_val
#print axioms SCBMuHi.cas_hi
#print axioms SCBMuHi.it_add
#print axioms SCBMuHi.str_mu_hi
