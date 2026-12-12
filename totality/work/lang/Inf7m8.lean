/-
  lang/Inf7m8 — T43, cycle 538: **p ≡ 7 (mod 8), p ≡ 1 (mod n) beyond every bound, for every odd squarefree n ≥ 3.**

  y = 2w², w = nO (odd), so y ≡ 2 (mod 4) and PhiSq4.sqfree4 gives F ≡ 3 (mod 4) with Inv(n, y, F). For a prime r | F, y has odd
  order n, so y = (y^((n+1)/2))² and 2 = y·(w⁻¹)² is a square mod r, hence r ≡ ±1 (mod 8) (TwoSupp); r ≡ 1 (mod n) by Fermat.
  ChebPowInf.hasG (modulus 4) gives a factor ≡ 3 (mod 4), which is then ≡ 7 (mod 8).
    two_pm, inf_7m8
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.InfSq3
import lang.Inf3mod8
import lang.HasseCM

namespace PhiSq

open FTAChain ZMod Cheb TwoPrime PhiInv

/-- 2 a square mod an odd prime r ⇒ r ≡ ±1 (mod 8). -/
theorem two_pm (l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (hodd : ∀ c, l + 1 + 1 = 2 * c → False)
    (z : Zp (l + 1)) (hz : (ring (l + 1)).mul z z = (ring (l + 1)).add (ring (l + 1)).one (ring (l + 1)).one) :
    ∃ b, l + 1 + 1 = b * 8 + 1 ∨ l + 1 + 1 = b * 8 + 7 := by
  have hPr : Pr (l + 1 + 1) := ⟨⟨l, rfl⟩, hq⟩
  have h2 : (ring (l + 1)).mul (mk (l + 1) z.val) (mk (l + 1) z.val) = mk (l + 1) 2 := by
    rw [mk_val, Inf3mod8.two_eq]; exact hz
  have hsq := Inf3mod8.sq_rem l z.val h2
  obtain ⟨b, r, hb, hr⟩ := Inf7mod8.mod8 (l + 1 + 1)
  match r, hr with
  | 0, _ => exact absurd hb (fun e => hodd (4 * b) (by rw [e]; lib_nat))
  | 1, _ => exact ⟨b, Or.inl hb⟩
  | 2, _ => exact absurd hb (fun e => hodd (4 * b + 1) (by rw [e]; lib_nat))
  | 3, _ =>
    exfalso
    have e : (b + b) + ((b + b) + 1) + ((b + b) + ((b + b) + 1)) + 1 = l + 1 + 1 := by rw [hb]; lib_nat
    exact TwoSupp.two_8m3 b (by rw [e]; exact hPr) ⟨z.val, by rw [e]; exact hsq⟩
  | 4, _ => exact absurd hb (fun e => hodd (4 * b + 2) (by rw [e]; lib_nat))
  | 5, _ =>
    exfalso
    have e : (b + b + 1) + ((b + b + 1) + 0) + ((b + b + 1) + ((b + b + 1) + 0)) + 1 = l + 1 + 1 := by rw [hb]; lib_nat
    exact TwoSupp.two_8m5 b (by rw [e]; exact hPr) ⟨z.val, by rw [e]; exact hsq⟩
  | 6, _ => exact absurd hb (fun e => hodd (4 * b + 3) (by rw [e]; lib_nat))
  | 7, _ => exact ⟨b, Or.inr hb⟩
  | r + 8, hr => exact absurd hr (fun h => Nat.lt_irrefl 8 (Nat.lt_of_le_of_lt (Nat.le_add_left 8 r) h))

theorem inf_7m8 (j : Nat) (L : List Nat) (hG : Good (j :: L)) (h0 : ∃ h, pr (j :: L) = 2 * h + 1) (B : Nat) :
    ∃ p, (∀ k, Dv k p → k = 1 ∨ k = p) ∧ B < p ∧ (∃ k, p = 8 * k + 7) ∧ ∃ q, p = q * pr (j :: L) + 1 := by
  obtain ⟨h, hh⟩ := h0
  obtain ⟨a, ha⟩ := Two2.ofac_odd (B + cs L + 1)
  have hOge := ofac_ge (B + cs L)
  have hw : pr (j :: L) * Two2.ofac (B + cs L + 1) = 2 * (2 * h * a + h + a) + 1 := by rw [hh, ha]; lib_nat
  generalize hW : pr (j :: L) * Two2.ofac (B + cs L + 1) = w at hw
  generalize hv : 2 * h * a + h + a = v at hw
  generalize hy : 2 * (w * w) = y
  have hy4 : y = 4 * (2 * (v * v + v)) + 2 := by rw [← hy, hw]; lib_nat
  have hwA : AllDv (j :: L) w := by
    rw [← hW, Nat.mul_comm]; exact allDv_mul _ _ _ (allDv_pr (j :: L))
  have hA : AllDv (j :: L) y := by
    rw [← hy]; exact allDv_mul 2 _ _ (allDv_mul w _ _ hwA)
  have hw1 : 1 ≤ w := by rw [hw]; exact Nat.le_add_left 1 _
  have hcy : cs L + 2 ≤ y := by
    have h1 : 1 ≤ pr (j :: L) := pr_pos _
    have e1 : cs L + 2 ≤ B + cs L + 1 + 1 := Nat.le_trans (Nat.le_add_left (cs L + 2) B) (Nat.le_of_eq (by lib_nat))
    have e2 : B + cs L + 1 ≤ w := by
      rw [← hW]; exact Nat.le_trans hOge (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ h1))
    have e3 : w + 1 ≤ y := by
      rw [← hy]
      exact Nat.le_trans (Nat.add_le_add_left hw1 w) (Nat.le_trans (Nat.le_of_eq (by lib_nat))
        (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one w).symm) (Nat.mul_le_mul_left w hw1))))
    exact Nat.le_trans e1 (Nat.le_trans (Nat.succ_le_succ e2) e3)
  obtain ⟨y', hy'⟩ := le_dest2 2 y (Nat.le_trans (Nat.le_add_left 2 (cs L)) hcy)
  rw [← hy'] at hA
  obtain ⟨F, I, l, _, hR⟩ := sqfree4 j L hG y' hA
  rw [show y' + 1 + 1 = y from hy'] at I l hR
  obtain ⟨f, hf⟩ := hR.1 _ hy4
  have hy1 : 1 ≤ y := Nat.le_trans (Nat.le_add_left 1 (cs L + 1)) hcy
  have hC : cs L < y ^ ph j L := Nat.le_trans (Nat.le_add_right (cs L + 1) 1) (Nat.le_trans hcy (pow_ge y hy1 _ (ph_pos j L)))
  have hF2 := PhiSize.two_le _ _ _ l hC
  have hFodd : ∀ r, F = r * 2 → False := fun r hr => InfSplit.odd_not_dv2 (2 * f + 1) r (by rw [← hr, hf]; lib_nat)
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
  obtain ⟨hO, hg⟩ := (I q' 0 hq'').1 (dv_pow1 _ _ hqF)
  have hn2 : 2 ≤ pr (j :: L) := Nat.le_trans (Nat.le_add_left 2 j) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.mul_le_mul_right (j + 1 + 1) (pr_pos L)))
  obtain ⟨n', hn'⟩ := le_dest2 1 _ (Nat.le_trans (Nat.le_add_left 1 1) hn2)
  have hqy : Dv (q' + 1 + 1) y → False := fun hd => by
    have hg1 : Dv (q' + 1 + 1) (gN y (pr (j :: L))) := dv_base _ 0 _ hg
    rw [← hn', Nat.add_comm n' 1, gN_one] at hg1
    exact dv_one_absurd q' (dv_sub (q' + 1) (y * gN y n') 1 (dv_trans _ _ _ hd ⟨gN y n', Nat.mul_comm _ _⟩)
      (by rw [Nat.add_comm (y * gN y n') 1]; exact hg1))
  have hqw : Dv (q' + 1 + 1) w → False := fun hd => hqy (by rw [← hy]; exact dv_mul_left 2 _ _ (dv_mul_left w _ _ hd))
  have hodd : ∀ c, q' + 1 + 1 = 2 * c → False := fun c hc => by
    rcases hq'' 2 ⟨c, hc.trans (Nat.mul_comm 2 c)⟩ with e | e
    · exact Nat.noConfusion (Nat.succ.inj e)
    · exact hqy (by rw [← e, ← hy]; exact ⟨w * w, by lib_nat⟩)
  refine ⟨q' + 2, hq, ?_, ?_, ?_⟩
  · cases Nat.lt_or_ge B (q' + 2) with
    | inl hlt => exact hlt
    | inr hge =>
      exfalso
      rcases EveryPrime.nat_even_odd (q' + 2) with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact hodd i hi
      · have hle : i ≤ 2 * i + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left i i) (Nat.le_of_eq (by lib_nat)))
        have hB : 2 * i + 1 ≤ B + cs L := by rw [hi] at hge; exact Nat.le_trans hge (Nat.le_add_right B _)
        have hqO := Two2.dv_ofac (B + cs L + 1) i (Nat.succ_le_succ (Nat.le_trans hle hB))
        apply hqw
        show Dv (q' + 2) w
        rw [hi, ← hW]
        exact dv_trans _ _ _ hqO ⟨pr (j :: L), rfl⟩
  · -- q ≡ 7 (mod 8): q ≡ 3 (mod 4) and 2 is a square mod q
    rcases EveryPrime.nat_even_odd q' with ⟨i, hi⟩ | ⟨m, hm⟩
    · exact absurd (show q' + 1 + 1 = 2 * (i + 1) by rw [hi]; lib_nat) (hodd (i + 1))
    · subst hm
      have hW0 : emb (ring (2 * m + 1 + 1)) w ≠ (ring (2 * m + 1 + 1)).zero := fun e => hqw (dv_of_emb _ _ e)
      have hinv := ZMod.inv_exists (2 * m + 1) hq'' _ hW0
      generalize Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) w) (2 * m + 1) = iw at hinv
      have hYn := hO.1
      rw [hh] at hYn
      have hY : emb (ring (2 * m + 1 + 1)) y = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)
          ((ring (2 * m + 1 + 1)).mul (emb (ring (2 * m + 1 + 1)) w) (emb (ring (2 * m + 1 + 1)) w)) := by
        rw [← hy, emb_mul, emb_mul]; show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) _ = _; lib_ring
      have hsq : (ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) y) (h + 1))
          (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) y) (h + 1)) = emb (ring (2 * m + 1 + 1)) y := by
        rw [← HasseCM.pw_add', show h + 1 + (h + 1) = (2 * h + 1) + 1 by lib_nat]
        show (ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) _ (2 * h + 1)) _ = _
        rw [hYn]; lib_ring
      generalize Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) y) (h + 1) = t at hsq
      have hz : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t iw) ((ring (2 * m + 1 + 1)).mul t iw) =
          (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one := by
        calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t t) ((ring (2 * m + 1 + 1)).mul iw iw) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)
                ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul iw (emb (ring (2 * m + 1 + 1)) w)) ((ring (2 * m + 1 + 1)).mul iw (emb (ring (2 * m + 1 + 1)) w))) := by
              rw [hsq, hY]; lib_ring
          _ = _ := by rw [hinv]; lib_ring
      obtain ⟨b8, hb8⟩ := two_pm (2 * m + 1) hq'' hodd _ hz
      rcases hb8 with e | e
      · exfalso
        have := Inf3mod8.uniq_rem 3 (2 * b8) b 1 3 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 2)) (Nat.lt_succ_self 3)
          ((show (2 * b8) * (3 + 1) + 1 = b8 * 8 + 1 by lib_nat).trans (e.symm.trans (hb.trans (by lib_nat))))
        exact Nat.noConfusion (Nat.succ.inj this)
      · exact ⟨b8, by show 2 * m + 1 + 1 + 1 = _; rw [e]; lib_nat⟩
  · rcases EveryPrime.nat_even_odd q' with ⟨i, hi⟩ | ⟨m, hm⟩
    · exact absurd (show q' + 1 + 1 = 2 * (i + 1) by rw [hi]; lib_nat) (hodd (i + 1))
    · subst hm
      have hX0 : emb (ring (2 * m + 1 + 1)) y ≠ (ring (2 * m + 1 + 1)).zero := fun e => hqy (dv_of_emb _ _ e)
      obtain ⟨r, hr⟩ := hO.2 _ (Cyclo2l.ferm1 m hq'' _ hX0)
      exact ⟨r, by show 2 * m + 1 + 1 + 1 = _; rw [hr]⟩

end PhiSq

#print axioms PhiSq.two_pm
#print axioms PhiSq.inf_7m8
