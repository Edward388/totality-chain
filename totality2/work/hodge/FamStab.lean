/-
  hodge/FamStab.lean — T41 cycle 1205 (goal G770b): F_p is stable under the units ≡ 1 (mod 14), for every prime p with
  gcd(14, p) = 1, i₀ < p, 1 + 14i₀ = p·x₀:
    gl_mem'     k < n ⇒ f k ∈ gl f n
    fam_stab    t = 1 + 14j with gcd(t, p) = 1  ⇒  ∀ x ∈ F_p, (t·x) mod 14p ∈ F_p
  (the moved element y = p(x₀ + 6) is fixed: t·y ≡ y; a coset element 1 + 14k goes to 1 + 14·((k + j(1+14k)) mod p),
  which is not the omitted index i₀ since p ∤ t(1 + 14k)).
    stab_sub    a unit t prime to p with t mod 14p ∈ F_p is ≡ 1 (mod 14) (so t ≢ 1 moves 1 ∈ F_p off F_p).
  With FamOrbit: the Galois orbit of F_p has at most
  φ(14) = 6 members for every such p — exactly 6 by stab_sub.

  Lean 4 core plus hodge/FamIndec3, lib/Gcd (euclid_prime).
-/
import hodge.FamIndec3

namespace FamStab
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp FamBal FamIndec1 FamIndec2 FamIndec3

theorem gl_mem' (f : Nat → Nat) : ∀ n k, k < n → f k ∈ gl f n
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | n + 1, k, h => by
    cases Nat.lt_or_ge k n with
    | inl hlt => exact List.Mem.tail _ (gl_mem' f n k hlt)
    | inr hge =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      subst e; exact List.Mem.head _

theorem fam_stab (p i0 x0 j : Nat) (hp1 : 1 < p) (hpr : ∀ d, d ∣ p → d = 1 ∨ d = p) (h14 : Nat.gcd 14 p = 1)
    (hi : i0 < p) (hx : 1 + 14 * i0 = p * x0) (hx6 : x0 + 6 < 14) (ht : Nat.gcd (1 + 14 * j) p = 1) :
    ∀ x, x ∈ fam p i0 → ((1 + 14 * j) * x) % (14 * p) ∈ fam p i0 := by
  intro x hxm
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le 1) hp1
  have h0 : p ∣ 1 + 14 * i0 := ⟨x0, hx⟩
  have hm : 0 < 14 * p := Nat.mul_pos (Nat.succ_pos 13) hp
  have ⟨k, hk, ek⟩ := gl_mem _ p x hxm
  cases e : Nat.beq k i0 with
  | true =>
    have ek0 := Nat.eq_of_beq_eq_true e
    subst ek0
    have ex : x = 1 + 14 * k + 6 * p := by
      rw [← ek]; show (if Nat.beq k k = true then 1 + 14 * k + 6 * p else 1 + 14 * k) = _; rw [beq_refl']; rfl
    have hxy : x = p * (x0 + 6) := by rw [ex, hx]; lib_nat
    have hlt : x < 14 * p := by
      rw [hxy, show 14 * p = p * 14 by lib_nat]
      exact Nat.mul_lt_mul_of_le_of_lt (Nat.le_refl p) hx6 hp
    have e2 : (1 + 14 * j) * x = x + (j * (x0 + 6)) * (14 * p) := by
      calc (1 + 14 * j) * x = x + 14 * j * x := by lib_nat
        _ = x + 14 * j * (p * (x0 + 6)) := by rw [← hxy]
        _ = _ := by lib_nat
    rw [e2, add_mul_mod' _ _ hm, mod_lt' x _ hlt, ex]
    have := gl_mem' (fun k' => if Nat.beq k' k then 1 + 14 * k' + 6 * p else 1 + 14 * k') p k hk
    have hv : (if Nat.beq k k = true then 1 + 14 * k + 6 * p else 1 + 14 * k) = 1 + 14 * k + 6 * p := by
      rw [beq_refl']; rfl
    rw [hv] at this; exact this
  | false =>
    have hk0 : k ≠ i0 := fun h => by rw [h, beq_refl'] at e; exact nomatch e
    have ex : x = 1 + 14 * k := by
      rw [← ek]; show (if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k) = _; rw [e]; rfl
    have hk' : (k + j * x) % p < p := Nat.mod_lt _ hp
    have e1 : (1 + 14 * j) * x = 1 + 14 * (k + j * x) := by rw [ex]; lib_nat
    rw [e1, mod_split 1 _ p hp (Nat.succ_lt_succ (Nat.succ_pos 12))]
    generalize hkk : (k + j * x) % p = k' at hk'
    have hne : k' ≠ i0 := by
      intro hki
      -- p ∣ (1 + 14j)·x
      have ⟨q, hq⟩ := div_mod p hp (k + j * x + 1) (k + j * x) (Nat.lt_succ_self _)
      rw [hkk, hki] at hq
      have hdv : p ∣ (1 + 14 * j) * x := ⟨x0 + 14 * q, by
        rw [e1, hq]
        calc 1 + 14 * (i0 + p * q) = (1 + 14 * i0) + 14 * p * q := by lib_nat
          _ = p * x0 + 14 * p * q := by rw [hx]
          _ = _ := by lib_nat⟩
      cases LibGcd.euclid_prime hpr hdv with
      | inl hpt =>
        have ⟨c, hc⟩ := APPair1.dvd_gcd p (1 + 14 * j) p (let ⟨u, hu⟩ := hpt; ⟨u, hu⟩) ⟨1, by lib_nat⟩
        rw [ht] at hc
        exact APPair1.one_eq_mul p c hc hp1
      | inr hpx =>
        rw [ex] at hpx
        exact hk0 (idx_unique p k i0 hp h14 hk hi hpx h0)
    have hb : Nat.beq k' i0 = false := by
      cases e3 : Nat.beq k' i0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true e3) hne
    have := gl_mem' (fun k'' => if Nat.beq k'' i0 then 1 + 14 * k'' + 6 * p else 1 + 14 * k'') p k' hk'
    have hv : (if Nat.beq k' i0 = true then 1 + 14 * k' + 6 * p else 1 + 14 * k') = 1 + 14 * k' := by
      rw [hb]; rfl
    rw [hv] at this; exact this

/-- conversely, a unit t (prime to p) with t mod 14p ∈ F_p (e.g. one fixing F_p, which contains 1) is ≡ 1 (mod 14) -/
theorem stab_sub (p i0 x0 t : Nat) (hp1 : 1 < p) (hx : 1 + 14 * i0 = p * x0) (ht : Nat.gcd t p = 1)
    (hmem : t % (14 * p) ∈ fam p i0) : t % 14 = 1 := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le 1) hp1
  have ⟨k, _, ek⟩ := gl_mem _ p _ hmem
  have ⟨q, hq⟩ := div_mod (14 * p) (Nat.mul_pos (Nat.succ_pos 13) hp) (t + 1) t (Nat.lt_succ_self t)
  cases e : Nat.beq k i0 with
  | true =>
    exfalso
    have ek0 := Nat.eq_of_beq_eq_true e
    subst ek0
    have ev : t % (14 * p) = p * (x0 + 6) := by
      rw [← ek]; show (if Nat.beq k k = true then 1 + 14 * k + 6 * p else 1 + 14 * k) = _
      rw [beq_refl']; show 1 + 14 * k + 6 * p = _; rw [hx]; lib_nat
    rw [ev] at hq
    have ⟨c, hc⟩ := APPair1.dvd_gcd p t p ⟨x0 + 6 + 14 * q, by rw [hq]; lib_nat⟩ ⟨1, by lib_nat⟩
    rw [ht] at hc
    exact APPair1.one_eq_mul p c hc hp1
  | false =>
    have ev : t % (14 * p) = 1 + 14 * k := by
      rw [← ek]; show (if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k) = _; rw [e]; rfl
    rw [ev] at hq
    have e2 : t = 1 + (k + p * q) * 14 := by rw [hq]; lib_nat
    rw [e2, add_mul_mod' _ _ (Nat.succ_pos 13)]

end FamStab

#print axioms FamStab.gl_mem'
#print axioms FamStab.fam_stab
#print axioms FamStab.stab_sub
