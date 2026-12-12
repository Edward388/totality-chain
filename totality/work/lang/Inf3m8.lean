/-
  lang/Inf3m8 — T43, cycle 539: **p ≡ 3 (mod 8), p ≡ 1 (mod 2n) beyond every bound, for every odd squarefree n ≥ 3.**

  The primitive part F of y^(2n) − 1 at y = 2w², w = nO: y ≡ 2 (mod 4), so F ≡ 3 (mod 4) (PhiSq4 with the list 2 :: primes of n).
  A prime r | F has ord_r y = 2n, so y^n = −1 and (−y)^n = 1 with n odd: −y is a square, hence −2 = −y·w⁻² is a square and
  r ≡ 1 or 3 (mod 8) (Inf3mod8.allowed3); also 2n | r − 1. A factor ≡ 3 (mod 4) is ≡ 3 (mod 8).
    mtwo, inf_3m8
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Inf7m8
import lang.Inf5m8

namespace PhiSq

open FTAChain ZMod Cheb TwoPrime PhiInv

/-- −2 a square mod an odd prime r ⇒ r ≡ 1 or 3 (mod 8). -/
theorem mtwo (l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (hodd : ∀ c, l + 1 + 1 = 2 * c → False)
    (z : Zp (l + 1)) (hz : (ring (l + 1)).mul z z = (ring (l + 1)).neg ((ring (l + 1)).add (ring (l + 1)).one (ring (l + 1)).one)) :
    ∃ b r, l + 1 + 1 = b * 8 + r ∧ (r = 1 ∨ r = 3) := by
  have hx : ∀ x, mk (l + 1) x = z → (∃ y, x = 2 * y + 1) → ∃ b r, l + 1 + 1 = b * 8 + r ∧ (r = 1 ∨ r = 3) := fun x hxz hxo => by
    apply Inf3mod8.allowed3 x l hxo hq
    apply md_zero_dv (l + 1)
    have h1 : (ring (l + 1)).add ((ring (l + 1)).mul (mk (l + 1) x) (mk (l + 1) x)) ((ring (l + 1)).add (ring (l + 1)).one (ring (l + 1)).one) = (ring (l + 1)).zero := by
      rw [hxz, hz]; lib_ring
    rw [TwoPower.mk_mul, ← Inf3mod8.two_eq, PrimeOneModQ.mk_add] at h1
    exact congrArg Subtype.val h1
  rcases EveryPrime.nat_even_odd z.val with ⟨i, hi⟩ | ⟨i, hi⟩
  · obtain ⟨m, hm⟩ : ∃ m, l + 1 + 1 = 2 * m + 1 := by
      rcases EveryPrime.nat_even_odd (l + 1 + 1) with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact absurd hc (hodd c)
      · exact ⟨c, hc⟩
    refine hx (z.val + (l + 1 + 1)) ?_ ⟨i + m, by rw [hi, hm]; lib_nat⟩
    exact Subtype.ext ((md_add_p (l + 1) z.val).trans (md_small (l + 1) z.val z.property))
  · exact hx z.val (mk_val _ z) ⟨i, hi⟩

theorem inf_3m8 (j : Nat) (L : List Nat) (hG : Good (j :: L)) (h0 : ∃ h, pr (j :: L) = 2 * h + 1) (B : Nat) :
    ∃ p, (∀ k, Dv k p → k = 1 ∨ k = p) ∧ B < p ∧ (∃ k, p = 8 * k + 3) ∧ ∃ s, p = s * (pr (j :: L) * 2) + 1 := by
  obtain ⟨h, hh⟩ := h0
  have hG2 : Good (0 :: j :: L) := ⟨StrongMult1.two_prime, fun hd => by
    obtain ⟨c, hc⟩ := hd; rw [hh] at hc; exact InfSplit.odd_not_dv2 h c hc, hG⟩
  obtain ⟨a, ha⟩ := Two2.ofac_odd (B + cs (j :: L) + 1)
  have hOge := ofac_ge (B + cs (j :: L))
  have hw : pr (j :: L) * Two2.ofac (B + cs (j :: L) + 1) = 2 * (2 * h * a + h + a) + 1 := by rw [hh, ha]; lib_nat
  generalize hW : pr (j :: L) * Two2.ofac (B + cs (j :: L) + 1) = w at hw
  generalize hv : 2 * h * a + h + a = v at hw
  generalize hy : 2 * (w * w) = y
  have hy4 : y = 4 * (2 * (v * v + v)) + 2 := by rw [← hy, hw]; lib_nat
  have hwA : AllDv (j :: L) w := by
    rw [← hW, Nat.mul_comm]; exact allDv_mul _ _ _ (allDv_pr (j :: L))
  have hA : AllDv (0 :: j :: L) y := ⟨⟨w * w, by rw [← hy]; lib_nat⟩, by rw [← hy]; exact allDv_mul 2 _ _ (allDv_mul w _ _ hwA)⟩
  have hw1 : 1 ≤ w := by rw [hw]; exact Nat.le_add_left 1 _
  have hcy : cs (j :: L) + 2 ≤ y := by
    have h1 : 1 ≤ pr (j :: L) := pr_pos _
    have e1 : cs (j :: L) + 2 ≤ B + cs (j :: L) + 1 + 1 := Nat.le_trans (Nat.le_add_left (cs (j :: L) + 2) B) (Nat.le_of_eq (by lib_nat))
    have e2 : B + cs (j :: L) + 1 ≤ w := by
      rw [← hW]; exact Nat.le_trans hOge (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ h1))
    have e3 : w + 1 ≤ y := by
      rw [← hy]
      exact Nat.le_trans (Nat.add_le_add_left hw1 w) (Nat.le_trans (Nat.le_of_eq (by lib_nat))
        (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one w).symm) (Nat.mul_le_mul_left w hw1))))
    exact Nat.le_trans e1 (Nat.le_trans (Nat.succ_le_succ e2) e3)
  obtain ⟨y', hy'⟩ := le_dest2 2 y (Nat.le_trans (Nat.le_add_left 2 _) hcy)
  rw [← hy'] at hA
  obtain ⟨F, I, l, _, hR⟩ := sqfree4 0 (j :: L) hG2 y' hA
  rw [show y' + 1 + 1 = y from hy'] at I l hR
  obtain ⟨f, hf⟩ := hR.1 _ hy4
  have hy1 : 1 ≤ y := Nat.le_trans (Nat.le_add_left 1 _) hcy
  have hC : cs (j :: L) < y ^ ph 0 (j :: L) :=
    Nat.le_trans (Nat.le_add_right (cs (j :: L) + 1) 1) (Nat.le_trans hcy (pow_ge y hy1 _ (ph_pos 0 (j :: L))))
  have hF2 := PhiSize.two_le _ _ _ l hC
  have hn1 : 1 ≤ pr (j :: L) := pr_pos _
  have hFodd : ∀ r, F = r * 2 → False := fun r hr => InfSplit.odd_not_dv2 (2 * f + 1) r (by rw [← hr, hf]; lib_nat)
  -- facts about a prime factor of F
  have hfac : ∀ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) → Dv (l + 1 + 1) F →
      (Dv (l + 1 + 1) y → False) ∧ (∃ s, l + 1 + 1 = s * (pr (j :: L) * 2) + 1) ∧ ∃ b r, l + 1 + 1 = b * 8 + r ∧ (r = 1 ∨ r = 3) := by
    intro l hq hdv
    obtain ⟨hO, hg⟩ := (I l 0 hq).1 (dv_pow1 _ _ hdv)
    have hpr2 : pr (0 :: j :: L) = pr (j :: L) * 2 := rfl
    rw [hpr2] at hO hg
    obtain ⟨n', hn'⟩ := le_dest2 1 (pr (j :: L) * 2) (Nat.le_trans hn1 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_add_left 1 1))))
    have hqy : Dv (l + 1 + 1) y → False := fun hd => by
      have hg1 : Dv (l + 1 + 1) (gN y (pr (j :: L) * 2)) := dv_base _ 0 _ hg
      rw [← hn', Nat.add_comm n' 1, gN_one] at hg1
      exact dv_one_absurd l (dv_sub (l + 1) (y * gN y n') 1 (dv_trans _ _ _ hd ⟨gN y n', Nat.mul_comm _ _⟩)
        (by rw [Nat.add_comm (y * gN y n') 1]; exact hg1))
    have hodd : ∀ c, l + 1 + 1 = 2 * c → False := fun c hc => by
      rcases hq 2 ⟨c, hc.trans (Nat.mul_comm 2 c)⟩ with e | e
      · exact Nat.noConfusion (Nat.succ.inj e)
      · exact hqy (by rw [← e, ← hy]; exact ⟨w * w, by lib_nat⟩)
    rcases EveryPrime.nat_even_odd l with ⟨i, hi⟩ | ⟨m, hm⟩
    · exact absurd (show l + 1 + 1 = 2 * (i + 1) by rw [hi]; lib_nat) (hodd (i + 1))
    · subst hm
      have hX0 : emb (ring (2 * m + 1 + 1)) y ≠ (ring (2 * m + 1 + 1)).zero := fun e => hqy (dv_of_emb _ _ e)
      obtain ⟨r, hr⟩ := hO.2 _ (Cyclo2l.ferm1 m hq _ hX0)
      refine ⟨hqy, ⟨r, by show 2 * m + 1 + 1 + 1 = _; rw [hr]⟩, ?_⟩
      -- Y^n = −1
      have hYn : Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) y) (pr (j :: L)) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := by
        have h2n : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) y) (pr (j :: L))) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))
            ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) y) (pr (j :: L))) (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero := by
          have e1 := hO.1
          rw [show pr (j :: L) * 2 = pr (j :: L) + pr (j :: L) by lib_nat, HasseCM.pw_add'] at e1
          calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) y) (pr (j :: L))) (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) y) (pr (j :: L)))) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_ring
            _ = _ := by rw [e1]; lib_ring
        rcases ZMod.nozd (2 * m + 1) hq _ _ h2n with e | e
        · exfalso
          have e' : Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) y) (pr (j :: L)) = (ring (2 * m + 1 + 1)).one := by
            calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) y) (pr (j :: L))) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
              _ = _ := by rw [e]; lib_ring
          exact no_half _ hn1 (hO.2 _ e')
        · calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) y) (pr (j :: L))) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_ring
            _ = _ := by rw [e]; lib_ring
      -- (−Y)^(h+1) squared is −Y
      have hmY : Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (emb (ring (2 * m + 1 + 1)) y)) (pr (j :: L)) = (ring (2 * m + 1 + 1)).one := by
        rw [show (ring (2 * m + 1 + 1)).neg (emb (ring (2 * m + 1 + 1)) y) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (emb (ring (2 * m + 1 + 1)) y) by lib_ring, Frobenius.pw_mul, hYn, hh, pw_m1]
        lib_ring
      rw [hh] at hmY
      have hsq : (ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (emb (ring (2 * m + 1 + 1)) y)) (h + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (emb (ring (2 * m + 1 + 1)) y)) (h + 1)) = (ring (2 * m + 1 + 1)).neg (emb (ring (2 * m + 1 + 1)) y) := by
        rw [← HasseCM.pw_add', show h + 1 + (h + 1) = (2 * h + 1) + 1 by lib_nat]
        show (ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) _ (2 * h + 1)) _ = _
        rw [hmY]; lib_ring
      have hW0 : emb (ring (2 * m + 1 + 1)) w ≠ (ring (2 * m + 1 + 1)).zero := fun e => hqy (by rw [← hy]; exact dv_mul_left 2 _ _ (dv_mul_left w _ _ (dv_of_emb _ _ e)))
      have hinv := ZMod.inv_exists (2 * m + 1) hq _ hW0
      generalize Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) w) (2 * m + 1) = iw at hinv
      generalize Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (emb (ring (2 * m + 1 + 1)) y)) (h + 1) = t at hsq
      have hY : emb (ring (2 * m + 1 + 1)) y = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul (emb (ring (2 * m + 1 + 1)) w) (emb (ring (2 * m + 1 + 1)) w)) := by
        rw [← hy, emb_mul, emb_mul]; show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) _ = _; lib_ring
      apply mtwo (2 * m + 1) hq hodd ((ring (2 * m + 1 + 1)).mul t iw)
      calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).mul iw iw) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul iw (emb (ring (2 * m + 1 + 1)) w)) ((ring (2 * m + 1 + 1)).mul iw (emb (ring (2 * m + 1 + 1)) w)))) := by
            rw [hsq, hY]; lib_ring
        _ = _ := by rw [hinv]; lib_ring
  have hall : ∀ l, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) → Dv (l + 1 + 1) F →
      (∃ a, l + 1 + 1 = a * (1 + 3) + 1) ∨ (∃ a, l + 1 + 1 = a * (1 + 3) + (1 + 2)) := by
    intro l hq hdv
    rcases EveryPrime.nat_even_odd l with ⟨i, hi⟩ | ⟨m, hm⟩
    · exfalso
      have h2 : l + 1 + 1 = 2 := by
        cases hq 2 ⟨i + 1, by rw [hi]; lib_nat⟩ with
        | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
        | inr e => exact e.symm
      rw [h2] at hdv; obtain ⟨r, hr⟩ := hdv; exact hFodd r hr
    · rcases EveryPrime.nat_even_odd m with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inr ⟨i, by rw [hm, hi]; lib_nat⟩
      · exact Or.inl ⟨i + 1, by rw [hm, hi]; lib_nat⟩
  obtain ⟨q, hq, ⟨b, hb⟩, hqF⟩ := hasG 1 F hall F F (Nat.le_refl _) (dv_refl _) ⟨f, by rw [hf]; lib_nat⟩
  have hq2 : 2 ≤ q := by rw [hb]; exact Nat.le_add_left _ _
  obtain ⟨q', hq'⟩ := le_dest2 2 q hq2
  rw [← hq'] at hq hqF hb
  have hq'' : ∀ e, Dv e (q' + 1 + 1) → e = 1 ∨ e = q' + 1 + 1 := hq
  obtain ⟨hqy, ⟨s, hs⟩, b8, r8, hb8, hr8⟩ := hfac q' hq'' hqF
  refine ⟨q' + 2, hq, ?_, ?_, ⟨s, hs⟩⟩
  · cases Nat.lt_or_ge B (q' + 2) with
    | inl hlt => exact hlt
    | inr hge =>
      exfalso
      rcases EveryPrime.nat_even_odd (q' + 2) with ⟨i, hi⟩ | ⟨i, hi⟩
      · rcases hq'' 2 ⟨i, hi.trans (Nat.mul_comm 2 i)⟩ with e | e
        · exact Nat.noConfusion (Nat.succ.inj e)
        · exact hqy (by rw [← e, ← hy]; exact ⟨w * w, by lib_nat⟩)
      · have hle : i ≤ 2 * i + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left i i) (Nat.le_of_eq (by lib_nat)))
        have hB : 2 * i + 1 ≤ B + cs (j :: L) := by rw [hi] at hge; exact Nat.le_trans hge (Nat.le_add_right B _)
        have hqO := Two2.dv_ofac (B + cs (j :: L) + 1) i (Nat.succ_le_succ (Nat.le_trans hle hB))
        apply hqy
        show Dv (q' + 2) y
        rw [hi, ← hy, ← hW]
        exact dv_trans _ _ _ hqO ⟨2 * (pr (j :: L) * Two2.ofac (B + cs (j :: L) + 1)) * pr (j :: L), by lib_nat⟩
  · rcases hr8 with e | e
    · exfalso
      rw [e] at hb8
      have := Inf3mod8.uniq_rem 3 (2 * b8) b 1 3 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 2)) (Nat.lt_succ_self 3)
        ((show (2 * b8) * (3 + 1) + 1 = b8 * 8 + 1 by lib_nat).trans (hb8.symm.trans (hb.trans (by lib_nat))))
      exact Nat.noConfusion (Nat.succ.inj this)
    · exact ⟨b8, by show q' + 1 + 1 = _; rw [hb8, e]; lib_nat⟩

end PhiSq

#print axioms PhiSq.mtwo
#print axioms PhiSq.inf_3m8
