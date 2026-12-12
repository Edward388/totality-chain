/-
  lang/InfSq3 — T43, cycle 534: **p ≡ 3 (mod 4), p ≡ 1 (mod n) beyond every bound, for every odd squarefree n ≥ 3**
  (n = Π of a list of distinct odd primes).

  y = 2·n·O with O = odd factorial up to B + c (c = PhiSq.cs L), so y ≡ 2 (mod 4), all q | y, and y > c. PhiSq4.sqfree4 gives F
  with Inv(n, y, F), y^φ ≤ cF and F ≡ 3 (mod 4); prime factors r of F have ord_r y = n, r ∤ y, so r is odd, > B, and n | r − 1;
  ChebPowInf.hasG (modulus 4) picks one ≡ 3 (mod 4).
    ofac_ge, inf_sq3
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.PhiSq4
import lang.PhiSqInf

namespace PhiSq

open FTAChain ZMod Cheb TwoPrime PhiInv

theorem ofac_ge : ∀ n, n + 1 ≤ Two2.ofac (n + 1)
  | 0 => Nat.le_refl 1
  | n + 1 => by
    show n + 1 + 1 ≤ Two2.ofac (n + 1) * (2 * (n + 1) + 1)
    have h1 : 1 ≤ Two2.ofac (n + 1) := Nat.le_trans (Nat.le_add_left 1 n) (ofac_ge n)
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_left (n + 1 + 1) (n + 1)) (Nat.le_of_eq (by lib_nat)))
      (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ h1))

theorem inf_sq3 (j : Nat) (L : List Nat) (hG : Good (j :: L)) (h0 : ∃ h, pr (j :: L) = 2 * h + 1) (B : Nat) :
    ∃ p, (∀ k, Dv k p → k = 1 ∨ k = p) ∧ B < p ∧ (∃ k, p = 4 * k + 3) ∧ ∃ q, p = q * pr (j :: L) + 1 := by
  obtain ⟨h, hh⟩ := h0
  obtain ⟨a, ha⟩ := Two2.ofac_odd (B + cs L + 1)
  have hOge := ofac_ge (B + cs L)
  -- y = 2·n·O = 2·(2u + 1)
  have hu : pr (j :: L) * Two2.ofac (B + cs L + 1) = 2 * (2 * h * a + h + a) + 1 := by rw [hh, ha]; lib_nat
  generalize hy : 2 * (pr (j :: L) * Two2.ofac (B + cs L + 1)) = y
  have hy4 : y = 4 * (2 * h * a + h + a) + 2 := by rw [← hy, hu]; lib_nat
  have hA : AllDv (j :: L) y := by
    rw [← hy]; exact allDv_mul 2 _ _ (by rw [Nat.mul_comm]; exact allDv_mul _ _ _ (allDv_pr (j :: L)))
  have hcy : cs L + 2 ≤ y := by
    rw [← hy]
    have h1 : 1 ≤ pr (j :: L) := pr_pos _
    have e1 : cs L + 2 ≤ 2 * (B + cs L + 1) :=
      Nat.le_trans (Nat.le_add_left (cs L + 2) (2 * B + cs L)) (Nat.le_of_eq (by lib_nat))
    exact Nat.le_trans e1 (Nat.mul_le_mul_left 2 (Nat.le_trans hOge
      (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ h1))))
  obtain ⟨y', hy'⟩ := le_dest2 2 y (Nat.le_trans (Nat.le_add_left 2 (cs L)) hcy)
  rw [← hy'] at hA
  obtain ⟨F, I, l, _, hR⟩ := sqfree4 j L hG y' hA
  rw [show y' + 1 + 1 = y from hy'] at I l hR
  obtain ⟨f, hf⟩ := hR.1 _ hy4
  have hy1 : 1 ≤ y := Nat.le_trans (Nat.le_add_left 1 (cs L + 1)) hcy
  have hC : cs L < y ^ ph j L := Nat.le_trans (Nat.le_add_right (cs L + 1) 1) (Nat.le_trans hcy (pow_ge y hy1 _ (ph_pos j L)))
  have hF2 := PhiSize.two_le _ _ _ l hC
  -- F odd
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
  refine ⟨q' + 2, hq, ?_, ⟨b, by show q' + 1 + 1 = _; rw [hb]; lib_nat⟩, ?_⟩
  · cases Nat.lt_or_ge B (q' + 2) with
    | inl hlt => exact hlt
    | inr hge =>
      exfalso
      rcases EveryPrime.nat_even_odd (q' + 2) with ⟨i, hi⟩ | ⟨i, hi⟩
      · obtain ⟨r, hr⟩ := dv_trans 2 (q' + 1 + 1) _ ⟨i, hi.trans (Nat.mul_comm 2 i)⟩ hqF
        exact hFodd r hr
      · have hle : i ≤ 2 * i + 1 := Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left i i) (Nat.le_of_eq (by lib_nat)))
        have hB : 2 * i + 1 ≤ B + cs L := by rw [hi] at hge; exact Nat.le_trans hge (Nat.le_add_right B _)
        have hqO := Two2.dv_ofac (B + cs L + 1) i (Nat.succ_le_succ (Nat.le_trans hle hB))
        apply hqy
        show Dv (q' + 2) y
        rw [hi, ← hy]
        exact dv_trans _ _ _ hqO ⟨2 * pr (j :: L), by lib_nat⟩
  · rcases EveryPrime.nat_even_odd q' with ⟨i, hi⟩ | ⟨m, hm⟩
    · exfalso
      obtain ⟨r, hr⟩ := dv_trans 2 (q' + 1 + 1) _ ⟨i + 1, by rw [hi]; lib_nat⟩ hqF
      exact hFodd r hr
    · subst hm
      have hX0 : emb (ring (2 * m + 1 + 1)) y ≠ (ring (2 * m + 1 + 1)).zero := fun e => hqy (dv_of_emb _ _ e)
      obtain ⟨r, hr⟩ := hO.2 _ (Cyclo2l.ferm1 m hq'' _ hX0)
      exact ⟨r, by show 2 * m + 1 + 1 + 1 = _; rw [hr]⟩

end PhiSq

#print axioms PhiSq.ofac_ge
#print axioms PhiSq.inf_sq3
