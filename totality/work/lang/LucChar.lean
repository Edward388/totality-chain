/-
  lang/LucChar — T43, cycle 510: geo(1 + v, ℓ) = v^(ℓ−1) in every commutative ring of prime characteristic ℓ (step P1 of
  ψ_ℓ(x) ≡ (x − 2)^((ℓ−1)/2) (mod ℓ)).

    TS v n m        Σ_{k<m} C(n, k+1)·v^k
    TS_succ         T(n+1, m+1) = T(n, m+1) + v·T(n, m) + 1        (Pascal)
    geo_TS          geo(1 + v, n) = T(n, n)
    TS_char_low     ℓ·1 = 0, m < ℓ ⇒ T(ℓ, m) = 0                    (ℓ | C(ℓ, k+1), Frobenius.dv_choose)
    geo_char        geo(1 + v, ℓ) = v^(ℓ−1)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Cheb
import lang.ChebAll

namespace Cheb

open FTAChain Frobenius

variable {R : Type} (K : DetChain.CRing R)

def TS (v : R) (n : Nat) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (TS v n m) (nsm K (Frobenius.C n (m + 1)) (Frobenius.pw K v m))

theorem TS_succ (v : R) (n : Nat) : ∀ m,
    TS K v (n + 1) (m + 1) = K.add (K.add (TS K v n (m + 1)) (K.mul v (TS K v n m))) K.one
  | 0 => by
    show K.add K.zero (nsm K (Frobenius.C n 0 + Frobenius.C n 1) (Frobenius.pw K v 0)) =
      K.add (K.add (K.add K.zero (nsm K (Frobenius.C n 1) (Frobenius.pw K v 0))) (K.mul v K.zero)) K.one
    rw [C_zero_right, nsm_add, nsm_one]
    show K.add K.zero (K.add K.one (nsm K (Frobenius.C n 1) K.one)) =
      K.add (K.add (K.add K.zero (nsm K (Frobenius.C n 1) K.one)) (K.mul v K.zero)) K.one
    generalize nsm K (Frobenius.C n 1) K.one = A
    lib_ring
  | m + 1 => by
    show K.add (TS K v (n + 1) (m + 1)) (nsm K (Frobenius.C n (m + 1) + Frobenius.C n (m + 1 + 1)) (Frobenius.pw K v (m + 1))) =
      K.add (K.add (K.add (TS K v n (m + 1)) (nsm K (Frobenius.C n (m + 1 + 1)) (Frobenius.pw K v (m + 1))))
        (K.mul v (K.add (TS K v n m) (nsm K (Frobenius.C n (m + 1)) (Frobenius.pw K v m))))) K.one
    rw [TS_succ v n m, nsm_add]
    have e2 : K.mul v (nsm K (Frobenius.C n (m + 1)) (Frobenius.pw K v m)) = nsm K (Frobenius.C n (m + 1)) (Frobenius.pw K v (m + 1)) := by
      rw [mul_nsm]; exact congrArg (nsm K (Frobenius.C n (m + 1))) (K.mul_comm _ _)
    rw [← e2]
    generalize nsm K (Frobenius.C n (m + 1)) (Frobenius.pw K v m) = A
    generalize nsm K (Frobenius.C n (m + 1 + 1)) (Frobenius.pw K v (m + 1)) = B
    lib_ring

theorem geo_TS (v : R) : ∀ n, geo K (K.add K.one v) n = TS K v n n
  | 0 => rfl
  | n + 1 => by
    have hs := geo_shift K (K.add K.one v) n
    show K.add (geo K (K.add K.one v) n) (Frobenius.pw K (K.add K.one v) n) = _
    rw [← hs, geo_TS v n, TS_succ]
    show _ = K.add (K.add (K.add (TS K v n n) (nsm K (Frobenius.C n (n + 1)) (Frobenius.pw K v n))) (K.mul v (TS K v n n))) K.one
    rw [C_above']
    show _ = K.add (K.add (K.add (TS K v n n) K.zero) (K.mul v (TS K v n n))) K.one
    lib_ring

theorem TS_char_low (v : R) (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) : ∀ m, m ≤ j + 1 → TS K v (j + 1 + 1) m = K.zero
  | 0, _ => rfl
  | m + 1, hm => by
    show K.add (TS K v (j + 1 + 1) m) (nsm K (Frobenius.C (j + 1 + 1) (m + 1)) (Frobenius.pw K v m)) = K.zero
    rw [TS_char_low v j hpr hp m (Nat.le_trans (Nat.le_succ m) hm)]
    obtain ⟨e, he⟩ := le_dest2 (m + 1) (j + 1) hm
    obtain ⟨q, hq⟩ := dv_choose j m hpr ⟨e, by rw [← he]; lib_nat⟩
    rw [hq, nsm_char K (j + 1 + 1) q hp]
    lib_ring

theorem geo_char (v : R) (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) : geo K (K.add K.one v) (j + 1 + 1) = Frobenius.pw K v (j + 1) := by
  rw [geo_TS]
  show K.add (TS K v (j + 1 + 1) (j + 1)) (nsm K (Frobenius.C (j + 1 + 1) (j + 1 + 1)) (Frobenius.pw K v (j + 1))) = _
  rw [TS_char_low K v j hpr hp (j + 1) (Nat.le_refl _), C_self, nsm_one]
  lib_ring

end Cheb

#print axioms Cheb.TS_succ
#print axioms Cheb.geo_TS
#print axioms Cheb.TS_char_low
#print axioms Cheb.geo_char
