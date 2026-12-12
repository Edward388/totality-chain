/-
  lang/TwoNorm2 — T43, cycle 134: p = u² + 2v² when −2 is a square mod p (the norm form of ℤ[√−2]).

  z² = −2 in 𝔽_p; Thue's grid (TwoSquares, Pigeon) gives u, v with p | u² + 2v², 0 < u² + 2v² < 3p:
    sq2_zero, two_mk, core2       as EisenNorm with 3 ↦ 2
    mult2                         u² + 2v² ∈ {p, 2p}
    case2                         u² + 2v² = 2p ⇒ u = 2u' and v² + 2u'² = p
    norm2                         ∃ u v, u² + 2v² = p
  The split primes of ℚ(√−2) are norms — the GL1 input for the CM curves with CM by ℤ[√−2].

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.EisenNorm
import lang.EveryPrime
import lang.InfSplit

namespace TwoNorm2

open FTAChain ZMod YMChain Pigeon QRChain

variable (m : Nat)

theorem sq2_zero (X Y z : Zp m) (hz : (ring m).mul z z = (ring m).neg ((ring m).add (ring m).one (ring m).one))
    (h : X = (ring m).mul z Y) : (ring m).add ((ring m).mul X X) ((ring m).mul ((ring m).add (ring m).one (ring m).one) ((ring m).mul Y Y)) = (ring m).zero := by
  rw [h]
  have e : (ring m).add ((ring m).mul ((ring m).mul z Y) ((ring m).mul z Y)) ((ring m).mul ((ring m).add (ring m).one (ring m).one) ((ring m).mul Y Y))
      = (ring m).mul ((ring m).add ((ring m).mul z z) ((ring m).add (ring m).one (ring m).one)) ((ring m).mul Y Y) := by lib_ring
  rw [e, hz, DetChain.add_neg' (ring m), DetChain.zero_mul']

theorem two_mk : (ring m).add (ring m).one (ring m).one = mk m 2 := by
  show (ring m).add (mk m 1) (mk m 1) = mk m 2
  rw [PrimeOneModQ.mk_add]

theorem core2 (z : Zp m) (hz : (ring m).mul z z = (ring m).neg ((ring m).add (ring m).one (ring m).one)) (k a b a' b' : Nat)
    (hk : k * k < m + 1) (ha : a ≤ k) (hb : b ≤ k) (ha' : a' ≤ k) (hb' : b' ≤ k) (hne : (a, b) ≠ (a', b'))
    (hc : (ring m).add (mk m a) ((ring m).mul z (mk m b)) = (ring m).add (mk m a') ((ring m).mul z (mk m b'))) :
    ∃ u v, Dv (m + 1) (u * u + 2 * (v * v)) ∧ 0 < u * u + 2 * (v * v) ∧ u * u + 2 * (v * v) < 3 * (m + 1) := by
  match Thue.dist_exists a a', Thue.dist_exists b' b with
  | ⟨u, hu⟩, ⟨v, hv⟩ =>
    refine ⟨u, v, ?_, ?_, ?_⟩
    · have hX := Thue.shift_eq (ring m) _ _ _ _ z hc
      have hs := sq2_zero m _ _ z hz hX
      rw [Thue.diff_sq m a a' u hu, Thue.diff_sq m b' b v hv, two_mk, TwoPower.mk_mul, TwoPower.mk_mul,
        TwoPower.mk_mul, PrimeOneModQ.mk_add] at hs
      exact md_zero_dv m _ (congrArg Subtype.val hs)
    · cases Nat.eq_zero_or_pos (u * u + 2 * (v * v)) with
      | inr h => exact h
      | inl h =>
        exfalso
        have hu0 : u * u = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_add_right (u * u) (2 * (v * v)))
        have hv3 : 2 * (v * v) = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_add_left (2 * (v * v)) (u * u))
        have hv0 : v * v = 0 := by
          cases hvv : v * v with
          | zero => rfl
          | succ w => rw [hvv] at hv3; exact Nat.noConfusion hv3
        have u0 := Thue.zero_of_sq u hu0
        have v0 := Thue.zero_of_sq v hv0
        apply hne
        have ea : a = a' := by
          cases hu with
          | inl e => rw [e, u0]; rfl
          | inr e => rw [e, u0]; rfl
        have eb : b = b' := by
          cases hv with
          | inl e => rw [e, v0]; rfl
          | inr e => rw [e, v0]; rfl
        rw [ea, eb]
    · have uk := Thue.dist_le a a' u k ha ha' hu
      have vk := Thue.dist_le b' b v k hb' hb hv
      have hu2 : u * u < m + 1 := Nat.lt_of_le_of_lt (Nat.mul_le_mul uk uk) hk
      have hv2 : v * v < m + 1 := Nat.lt_of_le_of_lt (Nat.mul_le_mul vk vk) hk
      have e1 : u * u + 2 * (v * v) = u * u + v * v + v * v := by lib_nat
      have e2 : 3 * (m + 1) = (m + 1) + (m + 1) + (m + 1) := by lib_nat
      rw [e1, e2]
      exact Nat.add_lt_add (Nat.add_lt_add hu2 hv2) hv2

theorem mult2 (n : Nat) (h : Dv (m + 1) n) (h0 : 0 < n) (h3 : n < 3 * (m + 1)) :
    n = 1 * (m + 1) ∨ n = 2 * (m + 1) := by
  match h with
  | ⟨0, e⟩ => rw [e, Nat.zero_mul] at h0; exact absurd h0 (Nat.lt_irrefl 0)
  | ⟨1, e⟩ => exact Or.inl e
  | ⟨2, e⟩ => exact Or.inr e
  | ⟨c + 3, e⟩ =>
    exfalso
    have : 3 * (m + 1) ≤ n := by
      rw [e, show (c + 3) * (m + 1) = c * (m + 1) + 3 * (m + 1) by lib_nat]
      exact Nat.le_add_left _ _
    exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le h3 this)

theorem case2 (u v : Nat) (h : u * u + 2 * (v * v) = 2 * (m + 1)) : ∃ x y, x * x + 2 * (y * y) = m + 1 := by
  cases EveryPrime.nat_even_odd u with
  | inl hu =>
    match hu with
    | ⟨u', hu'⟩ =>
      refine ⟨v, u', ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1)
      rw [← h, hu']; lib_nat
  | inr hu =>
    exfalso
    match hu with
    | ⟨u', hu'⟩ =>
      rw [hu'] at h
      exact InfSplit.odd_not_dv2 (2 * u' * u' + 2 * u' + v * v) (m + 1) (by rw [show (m + 1) * 2 = 2 * (m + 1) by lib_nat, ← h]; lib_nat)

/-- **p = u² + 2v² when −2 is a square mod p.** -/
theorem norm2 (J : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (z : Zp (J + 1))
    (hz : (ring (J + 1)).mul z z = (ring (J + 1)).neg ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one)) :
    ∃ u v, u * u + 2 * (v * v) = J + 1 + 1 := by
  match TwoSquares.isqrt (J + 1) with
  | ⟨k, hk1, hk2⟩ =>
    have hk : k * k < J + 1 + 1 := Nat.lt_succ_of_le hk1
    have hlen : J + 1 + 1 < (TwoSquares.grid (k + 1) (k + 1)).length := by
      rw [TwoSquares.len_grid]
      exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hk2) (fun e =>
        TwoSquares.not_square (J + 1) k (Nat.succ_le_succ (Nat.zero_le _)) hpr e.symm)
    match collision (fun x => md (J + 1) (x.1 + z.val * x.2)) (J + 1 + 1)
        (TwoSquares.grid (k + 1) (k + 1)) (TwoSquares.dist_grid (k + 1) (k + 1)) (fun x => md_lt _ _) hlen with
    | ⟨(a, b), (a', b'), hx, hx', hne, hf⟩ =>
      have ma := TwoSquares.mem_grid (k + 1) (a, b) (k + 1) hx
      have ma' := TwoSquares.mem_grid (k + 1) (a', b') (k + 1) hx'
      have hc : (ring (J + 1)).add (mk _ a) ((ring _).mul z (mk _ b))
          = (ring (J + 1)).add (mk _ a') ((ring _).mul z (mk _ b')) := by
        rw [← mk_val _ z, TwoPower.mk_mul, TwoPower.mk_mul, PrimeOneModQ.mk_add, PrimeOneModQ.mk_add]
        exact Subtype.ext hf
      match core2 (J + 1) z hz k a b a' b' hk (Nat.le_of_lt_succ ma.1) (Nat.le_of_lt_succ ma.2)
          (Nat.le_of_lt_succ ma'.1) (Nat.le_of_lt_succ ma'.2) hne hc with
      | ⟨u, v, hdv, h0, h3⟩ =>
        cases mult2 (J + 1) _ hdv h0 h3 with
        | inl e => exact ⟨u, v, e.trans (Nat.one_mul _)⟩
        | inr e => exact case2 (J + 1) u v e

end TwoNorm2

#print axioms TwoNorm2.sq2_zero
#print axioms TwoNorm2.two_mk
#print axioms TwoNorm2.core2
#print axioms TwoNorm2.mult2
#print axioms TwoNorm2.case2
#print axioms TwoNorm2.norm2
