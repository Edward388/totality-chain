/-
  lang/ChebPowAll — T43, cycle 412: **p ≡ −1 (mod ℓ^(e+1)) for every odd prime ℓ and every e.**

  Adds ℓ ≡ 1 (mod 8) to ChebPowInf. It is enough that N₀ ≡ −1 (mod ℓ): prime factors are ≡ ±1 (mod L = ℓ^(e+1)), and if all were
  ≡ 1 (mod L) then N₀ ≡ 1 (mod ℓ). So the descent runs on N ≡ −1 (mod ℓ) (hasM) and stops at a factor ≡ −1 (mod L).
  n = (x + ℓ)·P^(ℓ−1) as in ChebAll with x = c + c⁻¹ (c a non-residue): in 𝔽_ℓ, C_{ℓ^e}(x) = c^(ℓ^e) + c^(−ℓ^e) = x (frob_pow),
  so F(n) = f(C_{ℓ^e}(n)) ≡ f(x) = −1 (mod ℓ); in ℤ/n, F(n) ≡ f(C_M(0)) = f(0) = 1.
    frob_pow, exists_m1c, hasM, inf_pow8, inf_powall
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.ChebPowInf

namespace Cheb

open FTAChain ZMod YMChain ConicSum G4Gen G4Map InfSplit

variable (m : Nat)

theorem frob_pow (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : ∀ e (y : Zp (2 * m + 1 + 1)), Frobenius.pw (ring (2 * m + 1 + 1)) y ((2 * m + 1 + 1 + 1) ^ e) = y
  | 0, y => by show (ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one y = y; lib_ring
  | e + 1, y => by
    show Frobenius.pw (ring (2 * m + 1 + 1)) y ((2 * m + 1 + 1 + 1) ^ e * (2 * m + 1 + 1 + 1)) = y
    rw [← TwoPower.pwpow, frob_pow hpr e]
    exact ZMod.fermat (2 * m + 1) hpr y

theorem exists_m1c (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : ∃ c : Zp (2 * m + 1 + 1), c ≠ (ring (2 * m + 1 + 1)).zero ∧ fd (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).add c (iv m c)) (m + 1) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := by
  obtain ⟨c, hc0, hc1⟩ := PowerSum.exists_nonroot (2 * m + 1) hpr m (by rw [Nat.two_mul]; exact Nat.succ_le_succ (Nat.le_add_left m m))
  have hcm : Frobenius.pw (ring (2 * m + 1 + 1)) c (m + 1) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := by
    rcases Euler.euler_pm m hpr c hc0 with h | h
    · exact absurd h hc1
    · exact h
  have ei : (ring (2 * m + 1 + 1)).mul (iv m c) c = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ hc0
  have hp := phi_fd (ring (2 * m + 1 + 1)) c (iv m c) (by rw [(ring (2 * m + 1 + 1)).mul_comm]; exact ei) (m + 1)
  have hg := geo_mul (ring (2 * m + 1 + 1)) c (2 * (m + 1) + 1)
  have hF : Frobenius.pw (ring (2 * m + 1 + 1)) c (2 * (m + 1) + 1) = c := by
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by lib_nat]
    exact ZMod.fermat (2 * m + 1) hpr c
  rw [hF] at hg
  have hc1' : (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
    have : c = (ring (2 * m + 1 + 1)).one := by
      calc c = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [e]; lib_ring
    rw [this, TwoPower.pwone] at hc1
    exact hc1 rfl
  have hz : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (geo (ring (2 * m + 1 + 1)) c (2 * (m + 1) + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (geo (ring (2 * m + 1 + 1)) c (2 * (m + 1) + 1))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [hg]; lib_ring
  have hg1 : geo (ring (2 * m + 1 + 1)) c (2 * (m + 1) + 1) = (ring (2 * m + 1 + 1)).one := by
    rcases mul_eq_zero m hpr _ _ hz with e | e
    · exact absurd e hc1'
    · calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (geo (ring (2 * m + 1 + 1)) c (2 * (m + 1) + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [e]; lib_ring
  rw [hg1, hcm] at hp
  refine ⟨c, hc0, ?_⟩
  calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (fd (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).add c (iv m c)) (m + 1))) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := by rw [hp]


/-- Descent on N ≡ −1 (mod ℓ) to a prime factor ≡ −1 (mod L), when every prime factor of N₀ is ≡ ±1 (mod L) and ℓ | L. -/
theorem hasM (L N0 : Nat) (hLl : Dv (2 * m + 1 + 1 + 1) L)
    (hall : ∀ l, (∀ k, Dv k (l + 1 + 1) → k = 1 ∨ k = l + 1 + 1) → Dv (l + 1 + 1) N0 → Dv L (l + 1) ∨ Dv L (l + 1 + 1 + 1)) :
    ∀ G N, N ≤ G → Dv N N0 → (∃ a, N = a * (2 * m + 1 + 1 + 1) + (2 * m + 1 + 1)) →
    ∃ l, (∀ k, Dv k (l + 1 + 1) → k = 1 ∨ k = l + 1 + 1) ∧ Dv L (l + 1 + 1 + 1) ∧ Dv (l + 1 + 1) N
  | 0, N, hN', _, ⟨a, ha⟩ => absurd (ha ▸ hN') (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hNG, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * (2 * m + 1 + 1 + 1) + 2 * m) with
    | ⟨l, hl', hmin⟩ =>
    have hq := lp_prime _ l hl' hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl'
    have hlN0 := dv_trans _ _ _ hlN hN0
    rcases hall l hq hlN0 with ⟨r, hr⟩ | h1
    · obtain ⟨s, hs⟩ := hLl
      match hlN with
      | ⟨N', hN'⟩ =>
      match cofactorC (2 * m + 1 + 1) (r * s) N' a (by
          rw [show (r * s) * (2 * m + 1 + 1 + 1) + 1 = l + 1 + 1 by rw [show l + 1 + 1 = (l + 1) + 1 from rfl, hr, hs]; lib_nat, ← ha, hN']
          lib_nat) with
      | ⟨c, hc⟩ =>
      have hlt : N' ≤ G := by
        have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
        have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hNG))
      have hN'0 : Dv N' N0 := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
      match hasM L N0 ⟨s, hs⟩ hall G N' hlt hN'0 ⟨c, hc⟩ with
      | ⟨q, hq', hqL, hqN⟩ => exact ⟨q, hq', hqL, dv_trans _ N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩
    · exact ⟨l, hq, h1, hlN⟩

/-- **p ≡ −1 (mod ℓ^(e+1)) for ℓ = 2m + 3 prime with m + 1 ≡ 0 (mod 4)** (ℓ ≡ 1 mod 8). -/
theorem inf_pow8 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hd : ∃ i, m + 1 = 4 * i) (e B : Nat) :
    ∃ p, (∀ k, Dv k p → k = 1 ∨ k = p) ∧ B < p ∧ Dv ((2 * m + 1 + 1 + 1) ^ (e + 1)) (p + 1) := by
  obtain ⟨c, hc0', hx⟩ := exists_m1c m hpr
  generalize hxdef : (ring (2 * m + 1 + 1)).add c (iv m c) = x at hx
  have hP := pfac_pos (2 * m + 1 + 1) (B + 2)
  generalize hPdef : pfac (2 * m + 1 + 1) (B + 2) = P at hP
  have hPne : mk (2 * m + 1 + 1) P ≠ (ring (2 * m + 1 + 1)).zero := by rw [← hPdef]; exact pfac_ne m hpr (B + 2)
  have hge : 2 ≤ (x.val + (2 * m + 1 + 1 + 1)) * P ^ (2 * m + 1 + 1) :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left 2 (2 * m + 1)) (Nat.le_add_left _ x.val))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul (Nat.le_refl _) (pow_pos' P hP _)))
  obtain ⟨t, ht⟩ := le_dest2 _ _ hge
  -- n = t + 2 ≡ x (mod ℓ)
  have hemb : emb (ring (2 * m + 1 + 1)) (t + 2) = x := by
    rw [emb_mk, show t + 2 = (x.val + (2 * m + 1 + 1 + 1)) * P ^ (2 * m + 1 + 1) from ht, ← TwoPower.mk_mul,
      ← PrimeOneModQ.mk_add, ← PrimeOneModQ.mk_pow, mk_val,
      show mk (2 * m + 1 + 1) (2 * m + 1 + 1 + 1) = (ring (2 * m + 1 + 1)).zero from Subtype.ext (by show md (2 * m + 1 + 1) (2 * m + 1 + 1 + 1) = md (2 * m + 1 + 1) 0; rw [md_self]; rfl)]
    have hF : Frobenius.pw (ring (2 * m + 1 + 1)) (mk (2 * m + 1 + 1) P) (2 * m + 1 + 1) = (ring (2 * m + 1 + 1)).one := inv_exists (2 * m + 1) hpr _ hPne
    rw [hF]; lib_ring
  have hCx : C (ring (2 * m + 1 + 1)) x ((2 * m + 1 + 1 + 1) ^ e) = x := by
    rw [← hxdef, ← cheb (ring (2 * m + 1 + 1)) c (iv m c) (by rw [(ring (2 * m + 1 + 1)).mul_comm]; exact iv_mul_self m hpr _ hc0') _, frob_pow m hpr, frob_pow m hpr]
  obtain ⟨a, ha⟩ := pow_odd m e
  obtain ⟨t', ht'⟩ := c_ge t ((2 * m + 1 + 1 + 1) ^ e)
  -- N₀ ≡ −1 (mod ℓ)
  have hcong : Dv (2 * m + 1 + 1 + 1) (Npos t' (m + 1) + 1) := by
    apply dv_of_emb
    show (ring (2 * m + 1 + 1)).add (emb (ring (2 * m + 1 + 1)) (Npos t' (m + 1))) (ring (2 * m + 1 + 1)).one = _
    rw [← fd_pos, ← ht', ← C_emb, hemb, hCx, hx]; lib_ring
  have hc0 : ∃ c, Npos t' (m + 1) = c * (2 * m + 1 + 1 + 1) + (2 * m + 1 + 1) := by
    obtain ⟨c, hc⟩ := hcong
    match c, hc with
    | 0, hc => exact absurd (hc.trans (Nat.zero_mul _)) (fun h' => Nat.noConfusion h')
    | c + 1, hc => exact ⟨c, Nat.succ.inj (by show Npos t' (m + 1) + 1 = c * (2 * m + 1 + 1 + 1) + (2 * m + 1 + 1) + 1; rw [hc, Nat.succ_mul]; rfl)⟩
  -- N₀ ≡ f(0) = 1 (mod n)
  have hN1 : ∃ c, Npos t' (m + 1) = 1 + c * (t + 1 + 1) := by
    have h := fd_pos (ring (t + 1)) t' (m + 1)
    obtain ⟨i, hi⟩ := hd
    rw [← ht', ← C_emb, emb_self, ha, Cz_odd, hi, show 4 * i = 4 * i + 0 from rfl, fz_per, emb_mk] at h
    have h' : mk (t + 1) 1 = mk (t + 1) (Npos t' (4 * i + 0)) := h
    unfold mk at h'
    have h1 := Subtype.mk.inj h'
    rw [md_small (t + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ t))] at h1
    obtain ⟨c, hc⟩ := md_spec (t + 1) (Npos t' (4 * i + 0))
    rw [← h1] at hc
    exact ⟨c, by rw [hi]; exact hc⟩
  obtain ⟨c1, hc1⟩ := hN1
  have hPn : Dv P (t + 2) := ⟨(x.val + (2 * m + 1 + 1 + 1)) * P ^ (2 * m + 1), by
    rw [ht]; show (x.val + (2 * m + 1 + 1 + 1)) * (P ^ (2 * m + 1) * P) = _
    generalize P ^ (2 * m + 1) = Y; lib_nat⟩
  -- small primes q ≠ ℓ divide n, hence not N₀
  have hsmall : ∀ q, 1 ≤ q → q ≤ B + 2 → md (2 * m + 1 + 1) q ≠ 0 → Dv q (Npos t' (m + 1)) → Dv q 1 := by
    intro q h1 h2 hq hqN
    obtain ⟨s, hs⟩ := dv_trans _ _ _ (hPdef ▸ dv_pfac (2 * m + 1 + 1) (B + 2) q h1 h2 hq) hPn
    obtain ⟨r, hr⟩ := hqN
    match q, h1 with
    | q' + 1, _ =>
      exact dv_sub q' (c1 * s * (q' + 1)) 1 ⟨c1 * s, by lib_nat⟩ ⟨r, by rw [← hr, hc1, show t + 1 + 1 = t + 2 from rfl, hs]; lib_nat⟩
  have hodd : ∀ r, Npos t' (m + 1) ≠ r * 2 := fun r hr => by
    have h2 : md (2 * m + 1 + 1) 2 ≠ 0 := by
      rw [md_small _ 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))]; exact fun h' => Nat.noConfusion h'
    exact dv_one_absurd 0 (hsmall 2 (Nat.le_add_left 1 1) (Nat.le_add_left 2 B) h2 ⟨r, hr⟩)
  have hall : ∀ l, (∀ k, Dv k (l + 1 + 1) → k = 1 ∨ k = l + 1 + 1) → Dv (l + 1 + 1) (Npos t' (m + 1)) →
      Dv ((2 * m + 1 + 1 + 1) ^ (e + 1)) (l + 1) ∨ Dv ((2 * m + 1 + 1 + 1) ^ (e + 1)) (l + 1 + 1 + 1) := by
    intro l hq hdv
    rcases EveryPrime.nat_even_odd l with ⟨j, hj⟩ | ⟨m', hm⟩
    · exfalso
      have h2 : l + 1 + 1 = 2 := by
        cases hq 2 ⟨j + 1, by rw [hj]; lib_nat⟩ with
        | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
        | inr e => exact e.symm
      rw [h2] at hdv
      obtain ⟨r, hr⟩ := hdv
      exact hodd r hr
    · subst hm
      have hx' : fd (ring (2 * m' + 1 + 1)) (C (ring (2 * m' + 1 + 1)) (emb (ring (2 * m' + 1 + 1)) (t + 2)) ((2 * m + 1 + 1 + 1) ^ e)) (m + 1)
          = (ring (2 * m' + 1 + 1)).zero := by rw [C_emb, ht', fd_pos, emb_dv _ _ hdv]
      rcases rootp m' hq (2 * m + 1) (m + 1) e hpr (by lib_nat) (Fp2Sqrt.two_ne m') _ hx' with h | h | h3
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        rw [geo_one_emb] at h3
        have hdl := dv_of_emb (2 * m' + 1 + 1) _ h3
        cases hpr _ hdl with
        | inl e => exact Nat.noConfusion (Nat.succ.inj e)
        | inr e =>
          rw [e] at hdv
          exact dv_one_absurd (2 * m + 1) (dv_sub (2 * m + 1 + 1) _ 1 hdv hcong)
  obtain ⟨q', hq, hqL, hqN⟩ := hasM m _ (Npos t' (m + 1)) ⟨(2 * m + 1 + 1 + 1) ^ e, rfl⟩ hall _ _ (Nat.le_refl _) (dv_refl _) hc0
  refine ⟨q' + 1 + 1, hq, ?_, hqL⟩
  cases Nat.lt_or_ge B (q' + 1 + 1) with
  | inl h => exact h
  | inr h =>
    exfalso
    have hmq : md (2 * m + 1 + 1) (q' + 1 + 1) ≠ 0 := fun hm => by
      have hlq := md_zero_dv (2 * m + 1 + 1) (q' + 1 + 1) hm
      cases hq _ hlq with
      | inl e => exact Nat.noConfusion (Nat.succ.inj e)
      | inr e =>
        rw [← e] at hqN
        exact dv_one_absurd (2 * m + 1) (dv_sub (2 * m + 1 + 1) _ 1 hqN hcong)
    have h1 := hsmall (q' + 1 + 1) (Nat.le_add_left 1 _) (Nat.le_trans h (Nat.le_add_right B 2)) hmq hqN
    exact dv_one_absurd q' h1

/-- **Dirichlet for p ≡ −1 (mod ℓ^(e+1)), every odd prime ℓ = 2m + 3, every e.** -/
theorem inf_powall (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (e B : Nat) :
    ∃ p, (∀ k, Dv k p → k = 1 ∨ k = p) ∧ B < p ∧ Dv ((2 * m + 1 + 1 + 1) ^ (e + 1)) (p + 1) := by
  obtain ⟨i, r, hir, hr⟩ := Order.divmod 3 (m + 1)
  match r, hr, hir with
  | 0, _, hir => exact inf_pow8 m hpr ⟨i, by rw [hir]; lib_nat⟩ e B
  | 1, _, hir => exact inf_pow m e hpr ⟨i, Or.inl (by rw [hir]; lib_nat)⟩ B
  | 2, _, hir => exact inf_pow m e hpr ⟨i, Or.inr (Or.inl (by rw [hir]; lib_nat))⟩ B
  | 3, _, hir => exact inf_pow m e hpr ⟨i, Or.inr (Or.inr (by rw [hir]; lib_nat))⟩ B
  | r + 4, hr, _ => exact absurd hr (fun h => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 r) h))

end Cheb

#print axioms Cheb.frob_pow
#print axioms Cheb.exists_m1c
#print axioms Cheb.hasM
#print axioms Cheb.inf_pow8
#print axioms Cheb.inf_powall
