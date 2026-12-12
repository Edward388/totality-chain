/-
  lib/KumField.lean — T46 shared library (G1568): R[x]/(x^r − c) is a field of order |R|^r — the general prime-degree
  extension (r = N + 1 prime, r ∣ Q − 1, c^((Q−1)/r) ≠ 1), packaged from LibKumNorm / LibKumFrob.

    prim_of_prime   r prime, w^r = 1, w ≠ 1 ⇒ w^k ≠ 1 for 1 ≤ k < r
    kum_inv         x ≠ 0 ⇒ ∃ y, x·y = 1      (y = x^(Q + … + Q^N) · Nm(x)⁻¹)
    kum_field       NoZD, inverses, Fermat x^(Q^r) = x and characteristic p for kumR N c, from:
                    R without zero divisors and with inverses, characteristic p, Q = p^e, a^Q = a on R,
                    Q = 1 + r·m, c ≠ 0, c^m ≠ 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KumNorm
import lib.PermPoly

namespace LibKumField
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibKumNorm

variable {R : Type} (K : CRing R)

theorem dvd_le {d k : Nat} (hk : 0 < k) (h : d ∣ k) : d ≤ k := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero => rw [ht, Nat.mul_zero] at hk; exact absurd hk (Nat.lt_irrefl 0)
  | succ t => rw [ht, show d * (t + 1) = d * t + d by lib_nat]; exact Nat.le_add_left d (d * t)

/-- **Prime order.** -/
theorem prim_of_prime (N : Nat) (hN : 1 ≤ N) (hr : LibZp.Prime1 N) (w : R) (hwr : pw K w (N + 1) = K.one) (hw : w ≠ K.one) :
    ∀ k, 1 ≤ k → k ≤ N → pw K w k ≠ K.one := fun k h1 hk hwk => by
  have hc : ∀ d, d ∣ k → d ∣ N + 1 → d = 1 := fun d hdk hdr => by
    cases hr d hdr with
    | inl e => exact e
    | inr e =>
      have := dvd_le h1 hdk
      rw [e] at this
      exact absurd (Nat.lt_of_le_of_lt this (Nat.lt_succ_of_le hk)) (Nat.lt_irrefl _)
  obtain ⟨e, t, het⟩ := LibPermPoly.pow_exp_inv hN hc
  have h1 : pw K w (k * e) = K.one := by rw [LibEuler.pw_mul_r, hwk, pw_one]
  rw [het, LibEuler.pw_add_r, LibEuler.pw_mul_r, hwr, pw_one] at h1
  apply hw
  rw [← h1]; show w = K.mul K.one (K.mul K.one w); lib_ring

section Inv
variable (N : Nat) (c : R) (hN : 1 ≤ N) (Q m : Nat) (hQ : Q = 1 + (N + 1) * m)
  (hadd : ∀ x y : TP R N, pw (kumR K N c) ((kumR K N c).add x y) Q = (kumR K N c).add (pw (kumR K N c) x Q) (pw (kumR K N c) y Q))
  (hF : ∀ a : R, pw K a Q = a) (hwr : pw K (pw K c m) (N + 1) = K.one)
  (hK : NoZD K) (hw : ∀ k, 1 ≤ k → k ≤ N → pw K (pw K c m) k ≠ K.one)

include hN hQ hadd hF hwr hK hw in
/-- **Inverses.** -/
theorem kum_inv (hinv : ∀ a, a ≠ K.zero → ∃ b, K.mul a b = K.one) (q2 : Nat) (hq2 : Q = q2 + 2)
    (x : TP R N) (hx : x ≠ (kumR K N c).zero) : ∃ y, (kumR K N c).mul x y = (kumR K N c).one := by
  have hs := nm_scalar K N c hN Q m hQ hadd hF hwr hK hw x
  have hb : coeff K N (Nm K N c Q x) 0 ≠ K.zero := fun hb0 => hx (nm_zero K N c hN Q m hQ hadd hF hwr q2 hq2 x (by
    rw [hs, hb0]; exact mono0_zero K N c))
  obtain ⟨b', hb'⟩ := hinv _ hb
  refine ⟨(kumR K N c).mul (pw (kumR K N c) x (Q * gs Q N)) (mono K N 0 b'), ?_⟩
  have e1 : (kumR K N c).mul x (pw (kumR K N c) x (Q * gs Q N)) = Nm K N c Q x := by
    unfold Nm
    rw [show gs Q (N + 1) = 1 + Q * gs Q N from rfl, LibEuler.pw_add_r]
    show _ = (kumR K N c).mul ((kumR K N c).mul (kumR K N c).one x) _
    rw [(kumR K N c).one_mul]
  rw [← (kumR K N c).mul_assoc, e1, hs, mono_mul K N c (j := 0) (k := 0) _ _ (Nat.zero_le N), hb']
  rfl

end Inv

/-- **The Kummer field of prime degree.** -/
theorem kum_field (hK : NoZD K) (hinv : ∀ a, a ≠ K.zero → ∃ b, K.mul a b = K.one)
    (N : Nat) (hN : 1 ≤ N) (hr : LibZp.Prime1 N) (p1 : Nat) (hp : LibZp.Prime1 p1) (hch : castN K (p1 + 1) = K.zero)
    (e Q m : Nat) (hQe : Q = (p1 + 1) ^ e) (hQ : Q = 1 + (N + 1) * m) (hF : ∀ a : R, pw K a Q = a)
    (c : R) (hc : c ≠ K.zero) (hw1 : pw K c m ≠ K.one) :
    NoZD (kumR K N c) ∧ (∀ x, x ≠ (kumR K N c).zero → ∃ y, (kumR K N c).mul x y = (kumR K N c).one) ∧
      (∀ x, pw (kumR K N c) x (Q ^ (N + 1)) = x) ∧ castN (kumR K N c) (p1 + 1) = (kumR K N c).zero := by
  have hadd : ∀ x y : TP R N, pw (kumR K N c) ((kumR K N c).add x y) Q = (kumR K N c).add (pw (kumR K N c) x Q) (pw (kumR K N c) y Q) := by
    rw [hQe]; exact frob_char K N c p1 hp hch e
  have hwr := wr_of K hK N Q m hQ c hc (hF c)
  have hw := prim_of_prime K N hN hr _ hwr hw1
  have hm : ∃ m', m = m' + 1 := by
    cases m with
    | zero => exact absurd rfl hw1
    | succ m' => exact ⟨m', rfl⟩
  obtain ⟨m', hm'⟩ := hm
  have hq2 : Q = ((N + 1) * m' + N) + 2 := by rw [hQ, hm']; lib_nat
  refine ⟨kum_nozd K N c hN Q m hQ hadd hF hwr hK hw _ hq2,
    fun x hx => kum_inv K N c hN Q m hQ hadd hF hwr hK hw hinv _ hq2 x hx,
    frob_period K N c hN Q m hQ hadd hF hwr, ?_⟩
  rw [castN_kum, hch]
  exact mono0_zero K N c

end LibKumField

#print axioms LibKumField.dvd_le
#print axioms LibKumField.prim_of_prime
#print axioms LibKumField.kum_inv
#print axioms LibKumField.kum_field
