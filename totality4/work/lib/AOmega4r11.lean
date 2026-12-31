/-
  lib/AOmega4r11.lean — T46 shared library (no odd perfect number 3^a 5^b 11^c s^d):
    low_lin          A = B + D, x ≤ X, D X < B  ⇒  A x < B (x + 1)
    four_le          even exponent ≥ 1 and ≠ 2  ⇒  ≥ 4
    case_s70         3^4 · 5 · 11^c · 71^d (c, d even) is not perfect: 3^4 ∣ σ(n) = 121 · 6 · σ(11^c) σ(71^d) is impossible
    case_b1          the case b = 1 (5 special): upper bound for s ≥ 101; a = 4: lower bound (s ≤ 69), s = 71, upper bound
                     (s ≥ 73); a = 6: 1093 = σ(3^6) forces s = 1093; a ≥ 8: lower bound (s ≤ 97)
    no_3_5_11_s      3^a 5^b 11^c s^d with s ≥ 23 prime and a, b, c, d ≥ 1 is not perfect
                     (b ≠ 1: lower bound with exponents (4, 2, 4) or (4, 5, 4) exceeds 2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigUpper
import lib.APerfDvd
import lib.ASigOrdPar
import lib.AOddPerfect371117

namespace LibAOmega4r11
open DetChain LibInt LibAOddPerfectList LibAOddEuler LibASigLower LibASigUpper LibAPerfDvd

theorem low_lin {A B D X x : Nat} (hA : A = B + D) (hX : x ≤ X) (hDX : D * X < B) : A * x < B * (x + 1) := by
  have h1 : D * x < B := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left D hX) hDX
  rw [hA]
  have e1 : (B + D) * x = B * x + D * x := by lib_nat
  have e2 : B * (x + 1) = B * x + B := by lib_nat
  rw [e1, e2]; exact Nat.add_lt_add_left h1 _

theorem mulA (p q x : Nat) : p * (q * x) = p * q * x := by lib_nat

theorem four_le {P a : Nat} (he : evenE (P, a)) (h1 : 1 ≤ a) (h2 : a ≠ 2) : 4 ≤ a := by
  obtain ⟨j, hj⟩ := he
  have hj' : a = 2 * j := hj
  match j, hj' with
  | 0, e => rw [e] at h1; exact absurd h1 (by decide)
  | 1, e => exact absurd e h2
  | j + 2, e => rw [e]; exact Nat.le.intro (k := 2 * j) (by lib_nat)

/-! ### Bounds in closed form -/

theorem bound_a4_low (S : Nat) (hS : S + 1 ≤ 69) :
    2 * pmL (Q4 4 1 0 S 0) [4, 1, 4, 1] < sgL (Q4 4 1 0 S 0) [4, 1, 4, 1] := by
  show 2 * (3 ^ 4 * (5 ^ 1 * (11 ^ 4 * ((S + 1) ^ 1 * 1)))) < sg 3 4 * (sg 5 1 * (sg 11 4 * (sg (S + 1) 1 * 1)))
  have e1 : 2 * (3 ^ 4 * (5 ^ 1 * (11 ^ 4 * ((S + 1) ^ 1 * 1)))) = 11859210 * (S + 1) := by
    show 2 * (81 * (5 * (14641 * ((S + 1) ^ 1 * 1)))) = _
    rw [show (S + 1) ^ 1 = S + 1 from Nat.one_mul _]; generalize S + 1 = x
    rw [Nat.mul_one x, mulA 5 14641, mulA 81 (5 * 14641), mulA 2 (81 * (5 * 14641))]
  have e2 : sg 3 4 * (sg 5 1 * (sg 11 4 * (sg (S + 1) 1 * 1))) = 11692230 * (S + 1 + 1) := by
    show 121 * (6 * (16105 * ((1 + (S + 1) ^ 1) * 1))) = _
    rw [show (S + 1) ^ 1 = S + 1 from Nat.one_mul _]; generalize S + 1 = x
    rw [Nat.mul_one, Nat.add_comm 1 x, mulA 6 16105, mulA 121 (6 * 16105)]
  rw [e1, e2]
  exact low_lin (B := 11692230) (D := 166980) (X := 69) rfl hS (by decide)

theorem bound_a8_low (S : Nat) (hS : S + 1 ≤ 97) :
    2 * pmL (Q4 8 1 0 S 0) [8, 1, 4, 1] < sgL (Q4 8 1 0 S 0) [8, 1, 4, 1] := by
  show 2 * (3 ^ 8 * (5 ^ 1 * (11 ^ 4 * ((S + 1) ^ 1 * 1)))) < sg 3 8 * (sg 5 1 * (sg 11 4 * (sg (S + 1) 1 * 1)))
  have e1 : 2 * (3 ^ 8 * (5 ^ 1 * (11 ^ 4 * ((S + 1) ^ 1 * 1)))) = 960596010 * (S + 1) := by
    show 2 * (6561 * (5 * (14641 * ((S + 1) ^ 1 * 1)))) = _
    rw [show (S + 1) ^ 1 = S + 1 from Nat.one_mul _]; generalize S + 1 = x
    rw [Nat.mul_one x, mulA 5 14641, mulA 6561 (5 * 14641), mulA 2 (6561 * (5 * 14641))]
  have e2 : sg 3 8 * (sg 5 1 * (sg 11 4 * (sg (S + 1) 1 * 1))) = 950935830 * (S + 1 + 1) := by
    show 9841 * (6 * (16105 * ((1 + (S + 1) ^ 1) * 1))) = _
    rw [show (S + 1) ^ 1 = S + 1 from Nat.one_mul _]; generalize S + 1 = x
    rw [Nat.mul_one, Nat.add_comm 1 x, mulA 6 16105, mulA 9841 (6 * 16105)]
  rw [e1, e2]
  exact low_lin (B := 950935830) (D := 9660180) (X := 97) rfl hS (by decide)

/-- pmL / sgL only read the list's first components, so the exponents can be renamed. -/
theorem pm_q4 (a b c S d a' b' c' d' : Nat) (ms : List Nat) : pmL (Q4 a b c S d) ms = pmL (Q4 a' b' c' S d') ms := by
  match ms with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem sg_q4 (a b c S d a' b' c' d' : Nat) (ms : List Nat) : sgL (Q4 a b c S d) ms = sgL (Q4 a' b' c' S d') ms := by
  match ms with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ => rfl

/-! ### s = 71 -/

theorem p71 : LibPrimePow.Prime 71 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem no3_sig71 (j S : Nat) (hS : LibDivFun.sig intR 1 (71 ^ (2 * j)) = (S : Int)) : ¬ 3 ∣ S :=
  LibASigOrdPar.no_dvd_sig_even (P := 70) (N := 0) p71 (by decide) (by decide) (by decide) j S hS

theorem case_s70 (c d : Nat) (ec : evenE (10, c)) (ed : evenE (70, d)) (hp : primesP (Q4 4 1 c 70 d))
    (hd : distinctP (Q4 4 1 c 70 d))
    (h : LibDivFun.sig intR 1 (nval (Q4 4 1 c 70 d)) = 2 * ((nval (Q4 4 1 c 70 d) : Nat) : Int)) : False := by
  obtain ⟨j, hj⟩ := ec
  obtain ⟨i, hi⟩ := ed
  have hj' : c = 2 * j := hj
  have hi' : d = 2 * i := hi
  have hS : LibDivFun.sig intR 1 (nval (Q4 4 1 c 70 d)) = ((2 * nval (Q4 4 1 c 70 d) : Nat) : Int) := h
  obtain ⟨A, S1, hA, h1, e1⟩ := sig_split _ _ hp hd _ hS
  obtain ⟨B, S2, hB, h2, e2⟩ := sig_split _ _ hp.2 hd.2 S1 h1
  obtain ⟨C, S3, hC, h3, e3⟩ := sig_split _ _ hp.2.2 hd.2.2 S2 h2
  obtain ⟨D, S4, hD, h4, e4⟩ := sig_split _ _ hp.2.2.2 hd.2.2.2 S3 h3
  have hA' : A = 121 := sig_exact hp.1 hA
  have hB' : B = 6 := sig_exact hp.2.1 hB
  have hS4 : S4 = 1 := Int.ofNat.inj (h4.symm.trans (LibHeckeSigmaRel.sig_one intR))
  have hC' : LibDivFun.sig intR 1 (11 ^ (2 * j)) = (C : Int) := by rw [← hj']; exact hC
  have hD' : LibDivFun.sig intR 1 (71 ^ (2 * i)) = (D : Int) := by rw [← hi']; exact hD
  have hn : nval (Q4 4 1 c 70 d) = 3 * (135 * (11 ^ c * (71 ^ d * 1))) := by
    show 3 ^ 4 * (5 ^ 1 * (11 ^ c * (71 ^ d * 1))) = _
    show 81 * (5 * (11 ^ c * (71 ^ d * 1))) = _
    rw [mulA 81 5, mulA 3 135]
  have eq : 3 * (242 * (C * D)) = 3 * (3 * (90 * (11 ^ c * (71 ^ d * 1)))) := by
    have := e1.trans (by rw [e2, e3, e4, hA', hB', hS4] : A * S1 = 121 * (6 * (C * (D * 1))))
    rw [hn] at this
    have l : 3 * (242 * (C * D)) = 121 * (6 * (C * (D * 1))) := by
      rw [Nat.mul_one D, mulA 3 242, mulA 121 6]
    have r : 3 * (3 * (90 * (11 ^ c * (71 ^ d * 1)))) = 2 * (3 * (135 * (11 ^ c * (71 ^ d * 1)))) := by
      generalize 11 ^ c * (71 ^ d * 1) = X
      rw [mulA 3 90, mulA 3 (3 * 90), mulA 3 135, mulA 2 (3 * 135)]
    rw [l, r]; exact this.symm
  have e5 : 242 * (C * D) = 3 * (90 * (11 ^ c * (71 ^ d * 1))) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) eq
  have h3 : 3 ∣ 242 * (C * D) := ⟨_, e5⟩
  cases LibVal.euclid LibASigOrdPar.p3 h3 with
  | inl h242 =>
    obtain ⟨k, hk⟩ := h242
    exact LibAOddPerfect357.mod_ne 3 (r := 2) (s := 0) (by decide) (by decide) (by decide) 80 k hk
  | inr hCD =>
    cases LibVal.euclid LibASigOrdPar.p3 hCD with
    | inl hc3 => exact LibASigOrdPar.no3_sig11 j C hC' hc3
    | inr hd3 => exact no3_sig71 i D hD' hd3

/-! ### b = 1 -/

theorem p1093 : LibPrimePow.Prime 1093 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem not_prime99 (h : LibPrimePow.Prime 99) : False := by
  cases h.2 9 ⟨11, rfl⟩ with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)

theorem case_b1 (a c S d : Nat) (hp : primesP (Q4 a 1 c S d)) (hd : distinctP (Q4 a 1 c S d))
    (h : LibDivFun.sig intR 1 (nval (Q4 a 1 c S d)) = 2 * ((nval (Q4 a 1 c S d) : Nat) : Int))
    (ea : evenE (2, a)) (a4 : 4 ≤ a) (ec : evenE (10, c)) (c4 : 4 ≤ c) (ed : evenE (S, d)) (d1 : 1 ≤ d)
    (hS22 : 22 ≤ S) (hSe : ∃ t, S = 2 * t) : False := by
  cases Nat.lt_or_ge S 100 with
  | inr hge =>
    refine not_perfect_upper _ [UMode.free 2, UMode.exact 1, UMode.free 10, UMode.free 100] hp hd
      ⟨by decide, Nat.le_refl _, rfl, by decide, Nat.le_refl _, by decide, hge, trivial⟩ ?_ h
    show (2 + 1) * (sg (4 + 1) 1 * ((10 + 1) * ((100 + 1) * 1))) < 2 * (2 * ((4 + 1) ^ 1 * (10 * (100 * 1))))
    decide
  | inl hlt =>
    obtain ⟨j, hj⟩ := ea
    have hj' : a = 2 * j := hj
    match j, hj' with
    | 0, e => rw [e] at a4; exact absurd a4 (by decide)
    | 1, e => rw [e] at a4; exact absurd a4 (by decide)
    | 2, e =>
      -- a = 4
      have e4 : a = 4 := e
      subst e4
      obtain ⟨t, ht⟩ := hSe
      cases Nat.lt_or_ge t 35 with
      | inl t34 =>
        have hS69 : S + 1 ≤ 69 := by
          rw [ht]; exact Nat.succ_le_succ (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ t34)) (by decide))
        refine not_perfect_lower _ [4, 1, 4, 1] hp hd ⟨Nat.le_refl _, Nat.le_refl _, c4, d1, trivial⟩ ?_ h
        rw [pm_q4 4 1 c S d 4 1 0 0, sg_q4 4 1 c S d 4 1 0 0]
        exact bound_a4_low S hS69
      | inr t35 =>
        cases Nat.lt_or_ge t 36 with
        | inl t35' =>
          have et : t = 35 := Nat.le_antisymm (Nat.le_of_lt_succ t35') t35
          rw [et] at ht
          have e70 : S = 70 := ht
          subst e70
          exact case_s70 c d ec ed hp hd h
        | inr t36 =>
          have h72 : 72 ≤ S := by rw [ht]; exact Nat.mul_le_mul_left 2 t36
          refine not_perfect_upper _ [UMode.exact 4, UMode.exact 1, UMode.free 10, UMode.free 72] hp hd
            ⟨rfl, rfl, by decide, Nat.le_refl _, by decide, h72, trivial⟩ ?_ h
          show sg (2 + 1) 4 * (sg (4 + 1) 1 * ((10 + 1) * ((72 + 1) * 1)))
            < 2 * ((2 + 1) ^ 4 * ((4 + 1) ^ 1 * (10 * (72 * 1))))
          decide
    | 3, e =>
      -- a = 6: σ(3^6) = 1093 is prime, so s = 1093
      have e6 : a = 6 := e
      subst e6
      obtain ⟨Sx, hSx⟩ := sig_nat (3 ^ 6)
      have hx : Sx = 1093 := sig_exact (P := 2) hp.1 hSx
      have hm := odd_prime_in _ hp hd h (2, 6) (Or.inl rfl) Sx hSx p1093 (by decide) (by rw [hx]; exact ⟨1, rfl⟩)
      have e1093 : 1093 = S + 1 := memQ4 hm (by decide) (by decide) (by decide)
      have e2 : S = 1092 := (Nat.succ.inj e1093).symm
      rw [e2] at hlt
      exact absurd hlt (by decide)
    | k + 4, e =>
      -- a ≥ 8
      have a8 : 8 ≤ a := by rw [e]; exact Nat.le.intro (k := 2 * k) (by lib_nat)
      have hS97 : S + 1 ≤ 97 := by
        cases Nat.lt_or_ge S 97 with
        | inl h97 => exact h97
        | inr h97 =>
          obtain ⟨t, ht⟩ := hSe
          cases Nat.lt_or_ge t 49 with
          | inl t48 =>
            rw [ht] at h97
            exact absurd (Nat.le_trans h97 (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ t48))) (by decide)
          | inr t49 =>
            cases Nat.lt_or_ge t 50 with
            | inl t49' =>
              have et : t = 49 := Nat.le_antisymm (Nat.le_of_lt_succ t49') t49
              rw [et] at ht
              have e98 : S = 98 := ht
              rw [e98] at hp
              exact (not_prime99 hp.2.2.2.1).elim
            | inr t50 =>
              rw [ht] at hlt
              exact absurd (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 t50) hlt) (by decide)
      refine not_perfect_lower _ [8, 1, 4, 1] hp hd ⟨a8, Nat.le_refl _, c4, d1, trivial⟩ ?_ h
      rw [pm_q4 a 1 c S d 8 1 0 0, sg_q4 a 1 c S d 8 1 0 0]
      exact bound_a8_low S hS97

/-! ### Main theorem -/

/-- **No odd perfect number of the form 3^a 5^b 11^c s^d with s ≥ 23.** -/
theorem no_3_5_11_s (a b c S d : Nat) (hs : LibPrimePow.Prime (S + 1)) (hS22 : 22 ≤ S) (hSe : ∃ t, S = 2 * t)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd1 : 1 ≤ d)
    (h : LibDivFun.sig intR 1 (nval (Q4 a b c S d)) = 2 * ((nval (Q4 a b c S d) : Nat) : Int)) : False := by
  have hp : primesP (Q4 a b c S d) := ⟨LibASigOrdPar.p3, LibAPerfDvd.p5, LibASigOrdPar.p11, hs, trivial⟩
  have hd : distinctP (Q4 a b c S d) := LibAOddPerfectNo3.chain_distinct _
    ⟨(by decide : 2 < 4), (by decide : 4 < 10), Nat.lt_of_lt_of_le (by decide : 10 < 22) hS22, trivial⟩
  have ho : oddsP (Q4 a b c S d) := ⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨5, rfl⟩, hSe, trivial⟩
  have he := euler_form _ hp hd ho h
  obtain ⟨ea, he2⟩ := LibAOddPerfect371117.euler3 0 rfl he
  have a4 : 4 ≤ a := four_le ea ha (fun e => by
    subst e
    have e12 := a_ne2_35_11 b c S d hp hd h
    rw [e12] at hS22; exact absurd hS22 (by decide))
  have ec : evenE (10, c) := by
    cases he2 with
    | inl h5 => exact h5.2.1
    | inr h5 => exact (LibAOddPerfect371117.euler3 2 rfl h5.2).1
  have c4 : 4 ≤ c := four_le ec hc (fun e => by subst e; exact c_ne2 a b S d hp hd h)
  cases he2 with
  | inr h5 =>
    -- b even, so b ≥ 2
    have b2 : 2 ≤ b := even_pos h5.1 hb
    refine not_perfect_lower _ [4, 2, 4, 0] hp hd ⟨a4, b2, c4, Nat.zero_le d, trivial⟩ ?_ h
    show 2 * (3 ^ 4 * (5 ^ 2 * (11 ^ 4 * ((S + 1) ^ 0 * 1)))) < sg 3 4 * (sg 5 2 * (sg 11 4 * (sg (S + 1) 0 * 1)))
    show 2 * (3 ^ 4 * (5 ^ 2 * (11 ^ 4 * (1 * 1)))) < sg 3 4 * (sg 5 2 * (sg 11 4 * (1 * 1)))
    decide
  | inl h5 =>
    obtain ⟨t, ht⟩ := h5.1.2
    have ht' : b = 4 * t + 1 := ht
    cases t with
    | succ t =>
      have b5 : 5 ≤ b := by rw [ht']; exact Nat.le.intro (k := 4 * t) (by lib_nat)
      refine not_perfect_lower _ [4, 5, 4, 0] hp hd ⟨a4, b5, c4, Nat.zero_le d, trivial⟩ ?_ h
      show 2 * (3 ^ 4 * (5 ^ 5 * (11 ^ 4 * ((S + 1) ^ 0 * 1)))) < sg 3 4 * (sg 5 5 * (sg 11 4 * (sg (S + 1) 0 * 1)))
      show 2 * (3 ^ 4 * (5 ^ 5 * (11 ^ 4 * (1 * 1)))) < sg 3 4 * (sg 5 5 * (sg 11 4 * (1 * 1)))
      decide
    | zero =>
      have e1 : b = 1 := ht'
      subst e1
      exact case_b1 a c S d hp hd h ea a4 ec c4 h5.2.2.1 hd1 hS22 hSe

end LibAOmega4r11

#print axioms LibAOmega4r11.low_lin
#print axioms LibAOmega4r11.bound_a4_low
#print axioms LibAOmega4r11.bound_a8_low
#print axioms LibAOmega4r11.case_s70
#print axioms LibAOmega4r11.case_b1
#print axioms LibAOmega4r11.no_3_5_11_s

#print axioms LibAOmega4r11.mulA
#print axioms LibAOmega4r11.four_le
#print axioms LibAOmega4r11.pm_q4
#print axioms LibAOmega4r11.sg_q4
#print axioms LibAOmega4r11.p71
#print axioms LibAOmega4r11.no3_sig71
#print axioms LibAOmega4r11.p1093
#print axioms LibAOmega4r11.not_prime99
