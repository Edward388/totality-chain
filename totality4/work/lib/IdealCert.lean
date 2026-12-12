/-
  lib/IdealCert.lean — T46 shared library: ideal-membership certificates with any number of generators
  (agent2 BSD T39F-E1c-3: u^N v^N ∈ (L, E(P), E(Q)) for every coordinate pair ⇒ no common zero of the laws).
  Generators E_t (t ∈ ts) vanishing at the point; a certificate is y = Σ_t c_t E_t:
    cert_vanish      y = 0
    cert_pow_zero    no zero divisors: x^N certified ⇒ x = 0
    cert_prod_zero   (u v)^N certified ⇒ u = 0 ∨ v = 0
    cert_pairs       certificates for every pair (u_i, v_j) ⇒ ∀ i j, u_i = 0 ∨ v_j = 0
    cert_one_side    and u_i ≠ 0 for one i ⇒ v_j = 0 for all j (a nonzero point forces the other to vanish)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RootZeroTest
import lib.Sum

namespace LibIdealCert
open DetChain LibRing LibSum LibSemi

variable {R : Type} (K : CRing R)

/-- **A certified element vanishes where the generators do.** -/
theorem cert_vanish {T : Type} (E : T → R) (ts : List T) (c : T → R) (y : R)
    (hy : y = sum (toSemi K) (fun t => K.mul (c t) (E t)) ts) (hE : ∀ t, t ∈ ts → E t = K.zero) : y = K.zero :=
  hy.trans ((sum_ext_mem (toSemi K) _ (fun _ => K.zero) ts (fun t ht => by
    show K.mul (c t) (E t) = K.zero; rw [hE t ht]; lib_ring)).trans (sum_zero (toSemi K) ts))

/-- **x^N certified ⇒ x = 0** (no zero divisors). -/
theorem cert_pow_zero (hK : NoZD K) {T : Type} (E : T → R) (ts : List T) (c : T → R) (x : R) (N : Nat)
    (hy : pw K x N = sum (toSemi K) (fun t => K.mul (c t) (E t)) ts) (hE : ∀ t, t ∈ ts → E t = K.zero) : x = K.zero :=
  LibRootZeroTest.pw_eq_zero K hK x N (cert_vanish K E ts c _ hy hE)

/-- **(u v)^N certified ⇒ u = 0 ∨ v = 0.** -/
theorem cert_prod_zero (hK : NoZD K) {T : Type} (E : T → R) (ts : List T) (c : T → R) (u v : R) (N : Nat)
    (hy : pw K (K.mul u v) N = sum (toSemi K) (fun t => K.mul (c t) (E t)) ts) (hE : ∀ t, t ∈ ts → E t = K.zero) :
    u = K.zero ∨ v = K.zero :=
  hK u v (cert_pow_zero K hK E ts c _ N hy hE)

/-- **Certificates for every coordinate pair.** -/
theorem cert_pairs (hK : NoZD K) {T : Type} (E : T → R) (ts : List T) (n m : Nat) (u v : Nat → R)
    (c : Nat → Nat → T → R) (N : Nat)
    (hy : ∀ i j, i < n → j < m → pw K (K.mul (u i) (v j)) N = sum (toSemi K) (fun t => K.mul (c i j t) (E t)) ts)
    (hE : ∀ t, t ∈ ts → E t = K.zero) : ∀ i j, i < n → j < m → u i = K.zero ∨ v j = K.zero :=
  fun i j hi hj => cert_prod_zero K hK E ts (c i j) (u i) (v j) N (hy i j hi hj) hE

/-- **A nonzero coordinate on one side forces the other point to vanish.** -/
theorem cert_one_side (hK : NoZD K) {T : Type} (E : T → R) (ts : List T) (n m : Nat) (u v : Nat → R)
    (c : Nat → Nat → T → R) (N : Nat)
    (hy : ∀ i j, i < n → j < m → pw K (K.mul (u i) (v j)) N = sum (toSemi K) (fun t => K.mul (c i j t) (E t)) ts)
    (hE : ∀ t, t ∈ ts → E t = K.zero) (i : Nat) (hi : i < n) (hu : ¬ u i = K.zero) : ∀ j, j < m → v j = K.zero :=
  fun j hj => match cert_pairs K hK E ts n m u v c N hy hE i j hi hj with
    | Or.inl h => absurd h hu
    | Or.inr h => h

end LibIdealCert

#print axioms LibIdealCert.cert_vanish
#print axioms LibIdealCert.cert_pow_zero
#print axioms LibIdealCert.cert_prod_zero
#print axioms LibIdealCert.cert_pairs
#print axioms LibIdealCert.cert_one_side
