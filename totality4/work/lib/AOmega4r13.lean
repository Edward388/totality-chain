/-
  lib/AOmega4r13.lean — T46 shared library (no odd perfect number 3^a 5^b 13^c s^d):
    all_even_entry, euler_entry   in Euler's shape every entry is special or has even exponent
    lin4             the linear lower bound 2 c1 c2 c3 (S+1) < q1 q2 q3 (S+2) for S + 1 ≤ X from two closed checks
    memR4            a prime of 3^a 5^b 13^c s^d other than 3, 5, 13 is s
    exponent facts   c ≠ 1 (σ(13) = 14), a ≠ 4 and b ≠ 4 (11 ∣ σ(3^4), σ(5^4)), b = 2 ⇒ s = 31 (σ(25) = 31),
                     a = 6 ⇒ s = 1093, a = 8 ⇒ s = 757 (σ(3^8) = 13 · 757)
    no_3_5_13_s      3^a 5^b 13^c s^d with s ≥ 17 prime and a, b, c, d ≥ 1 is not perfect
                     (each case closed by a lower bound from minimal exponents or an upper bound with exact factors)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOmega4r11

namespace LibAOmega4r13
open DetChain LibInt LibAOddPerfectList LibAOddEuler LibASigLower LibASigUpper LibAPerfDvd LibAOmega4r11

theorem all_even_entry {x : Nat × Nat} : ∀ L : List (Nat × Nat), allL evenE L → entryP x L → evenE x
  | [], _, h => h.elim
  | _ :: L, ha, h => by
    cases h with
    | inl e => rw [e]; exact ha.1
    | inr h => exact all_even_entry L ha.2 h

theorem euler_entry {x : Nat × Nat} : ∀ L : List (Nat × Nat), eulerP L → entryP x L → special x ∨ evenE x
  | [], he, _ => he.elim
  | _ :: L, he, h => by
    cases he with
    | inl hs =>
      cases h with
      | inl e => rw [e]; exact Or.inl hs.1
      | inr h => exact Or.inr (all_even_entry L hs.2 h)
    | inr hs =>
      cases h with
      | inl e => rw [e]; exact Or.inr hs.1
      | inr h => exact euler_entry L hs.2 h

theorem lin4 (c1 c2 c3 q1 q2 q3 D X S : Nat) (hA : 2 * c1 * c2 * c3 = q1 * q2 * q3 + D) (hX : S + 1 ≤ X)
    (hDX : D * X < q1 * q2 * q3) :
    2 * (c1 * (c2 * (c3 * ((S + 1) ^ 1 * 1)))) < q1 * (q2 * (q3 * (sg (S + 1) 1 * 1))) := by
  show 2 * (c1 * (c2 * (c3 * ((S + 1) ^ 1 * 1)))) < q1 * (q2 * (q3 * ((1 + (S + 1) ^ 1) * 1)))
  rw [show (S + 1) ^ 1 = S + 1 from Nat.one_mul _]
  generalize S + 1 = x at hX ⊢
  have e1 : 2 * (c1 * (c2 * (c3 * (x * 1)))) = (2 * c1 * c2 * c3) * x := by lib_nat
  have e2 : q1 * (q2 * (q3 * ((1 + x) * 1))) = (q1 * q2 * q3) * (x + 1) := by lib_nat
  rw [e1, e2]
  exact low_lin hA hX hDX

def R4 (a b c S d : Nat) : List (Nat × Nat) := [(2, a), (4, b), (12, c), (S, d)]

theorem memR4 {a b c S d q : Nat} (h : memQ (R4 a b c S d) q) (h3 : q ≠ 3) (h5 : q ≠ 5) (h13 : q ≠ 13) :
    q = S + 1 := by
  rcases h with e | e | e | e | e
  · exact absurd e h3
  · exact absurd e h5
  · exact absurd e h13
  · exact e
  · exact e.elim

theorem p31 : LibPrimePow.Prime 31 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem p757 : LibPrimePow.Prime 757 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem p11 : LibPrimePow.Prime 11 := LibPrimeB.prime_of_isPrimeB (by decide)

/-- A listed prime power whose σ has the odd prime factor q forces s = q - 1 (as a P-value). -/
theorem forced {a b c S d : Nat} (hp : primesP (R4 a b c S d)) (hd : distinctP (R4 a b c S d))
    (h : LibDivFun.sig intR 1 (nval (R4 a b c S d)) = 2 * ((nval (R4 a b c S d) : Nat) : Int))
    (x : Nat × Nat) (hx : entryP x (R4 a b c S d)) (hpx : LibPrimePow.Prime (x.1 + 1))
    {q : Nat} (hq : LibPrimePow.Prime q) (hq2 : q ≠ 2) (h3 : q ≠ 3) (h5 : q ≠ 5) (h13 : q ≠ 13)
    (hdv : q ∣ sg (x.1 + 1) x.2) : q = S + 1 := by
  obtain ⟨Sx, hSx⟩ := sig_nat ((x.1 + 1) ^ x.2)
  have e := sig_exact hpx hSx
  exact memR4 (odd_prime_in _ hp hd h x hx Sx hSx hq hq2 (by rw [e]; exact hdv)) h3 h5 h13

/-! ### Cases by the exponent of 3 -/

theorem a2_case (c S d : Nat) (hS16 : 16 ≤ S) (c2 : 2 ≤ c) (d1 : 1 ≤ d) (b : Nat) (hb : b = 1 ∨ b = 2 ∨ 5 ≤ b) (hSe : ∃ t, S = 2 * t)
    (hp : primesP (R4 2 b c S d)) (hd : distinctP (R4 2 b c S d))
    (h : LibDivFun.sig intR 1 (nval (R4 2 b c S d)) = 2 * ((nval (R4 2 b c S d) : Nat) : Int)) : False := by
  rcases hb with e | e | b5
  · subst e
    refine not_perfect_upper _ [UMode.exact 2, UMode.exact 1, UMode.free 12, UMode.free 16] hp hd
      ⟨rfl, rfl, by decide, Nat.le_refl _, by decide, hS16, trivial⟩ ?_ h
    show sg (2 + 1) 2 * (sg (4 + 1) 1 * ((12 + 1) * ((16 + 1) * 1)))
      < 2 * ((2 + 1) ^ 2 * ((4 + 1) ^ 1 * (12 * (16 * 1))))
    decide
  · subst e
    have e31 := forced hp hd h (4, 2) (Or.inr (Or.inl rfl)) hp.2.1 p31 (by decide) (by decide) (by decide)
      (by decide) ⟨1, rfl⟩
    have e30 : S = 30 := (Nat.succ.inj e31).symm
    subst e30
    refine not_perfect_lower _ [2, 2, 2, 1] hp hd ⟨Nat.le_refl _, Nat.le_refl _, c2, d1, trivial⟩ ?_ h
    show 2 * (3 ^ 2 * (5 ^ 2 * (13 ^ 2 * (31 ^ 1 * 1)))) < sg 3 2 * (sg 5 2 * (sg 13 2 * (sg 31 1 * 1)))
    decide
  · obtain ⟨t, ht⟩ := hSe
    cases Nat.lt_or_ge t 22 with
    | inl t21 =>
      have hX : S + 1 ≤ 43 := by
        rw [ht]; exact Nat.succ_le_succ (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ t21)) (by decide))
      refine not_perfect_lower _ [2, 5, 2, 1] hp hd ⟨Nat.le_refl _, b5, c2, d1, trivial⟩ ?_ h
      show 2 * (3 ^ 2 * (5 ^ 5 * (13 ^ 2 * ((S + 1) ^ 1 * 1)))) < sg 3 2 * (sg 5 5 * (sg 13 2 * (sg (S + 1) 1 * 1)))
      exact lin4 _ _ _ _ _ _ (2 * 3 ^ 2 * 5 ^ 5 * 13 ^ 2 - sg 3 2 * sg 5 5 * sg 13 2) 43 S (by decide) hX (by decide)
    | inr t22 =>
      cases Nat.lt_or_ge t 23 with
      | inl t22' =>
        have et : t = 22 := Nat.le_antisymm (Nat.le_of_lt_succ t22') t22
        rw [et] at ht
        have e44 : S = 44 := ht
        rw [e44] at hp
        cases hp.2.2.2.1.2 5 ⟨9, rfl⟩ with
        | inl e => exact absurd e (by decide : ¬ (5 : Nat) = 1)
        | inr e => exact absurd e (by decide : ¬ (5 : Nat) = 45)
      | inr t23 =>
        have h46 : 46 ≤ S := by rw [ht]; exact Nat.mul_le_mul_left 2 t23
        refine not_perfect_upper _ [UMode.exact 2, UMode.free 4, UMode.free 12, UMode.free 46] hp hd
          ⟨rfl, by decide, Nat.le_refl _, by decide, Nat.le_refl _, by decide, h46, trivial⟩ ?_ h
        show sg (2 + 1) 2 * ((4 + 1) * ((12 + 1) * ((46 + 1) * 1)))
          < 2 * ((2 + 1) ^ 2 * (4 * (12 * (46 * 1))))
        decide

theorem a6_case (c S d : Nat) (hS16 : 16 ≤ S) (c2 : 2 ≤ c) (d1 : 1 ≤ d) (b : Nat) (hb : b = 1 ∨ b = 2 ∨ 5 ≤ b)
    (hp : primesP (R4 6 b c S d)) (hd : distinctP (R4 6 b c S d))
    (h : LibDivFun.sig intR 1 (nval (R4 6 b c S d)) = 2 * ((nval (R4 6 b c S d) : Nat) : Int)) : False := by
  have e1093 := forced hp hd h (2, 6) (Or.inl rfl) hp.1 p1093 (by decide) (by decide) (by decide) (by decide) ⟨1, rfl⟩
  have eS : S = 1092 := (Nat.succ.inj e1093).symm
  subst eS
  rcases hb with e | e | b5
  · subst e
    refine not_perfect_upper _ [UMode.exact 6, UMode.exact 1, UMode.free 12, UMode.free 1092] hp hd
      ⟨rfl, rfl, by decide, Nat.le_refl _, by decide, Nat.le_refl _, trivial⟩ ?_ h
    show sg (2 + 1) 6 * (sg (4 + 1) 1 * ((12 + 1) * ((1092 + 1) * 1)))
      < 2 * ((2 + 1) ^ 6 * ((4 + 1) ^ 1 * (12 * (1092 * 1))))
    decide
  · subst e
    have e31 := forced hp hd h (4, 2) (Or.inr (Or.inl rfl)) hp.2.1 p31 (by decide) (by decide) (by decide)
      (by decide) ⟨1, rfl⟩
    exact absurd e31 (by decide)
  · refine not_perfect_lower _ [6, 5, 2, 0] hp hd ⟨Nat.le_refl _, b5, c2, Nat.zero_le d, trivial⟩ ?_ h
    show 2 * (3 ^ 6 * (5 ^ 5 * (13 ^ 2 * (1 * 1)))) < sg 3 6 * (sg 5 5 * (sg 13 2 * (1 * 1)))
    decide

theorem a8_case (c S d : Nat) (hS16 : 16 ≤ S) (c2 : 2 ≤ c) (d1 : 1 ≤ d) (b : Nat) (hb : b = 1 ∨ b = 2 ∨ 5 ≤ b)
    (hp : primesP (R4 8 b c S d)) (hd : distinctP (R4 8 b c S d))
    (h : LibDivFun.sig intR 1 (nval (R4 8 b c S d)) = 2 * ((nval (R4 8 b c S d) : Nat) : Int)) : False := by
  have e757 := forced hp hd h (2, 8) (Or.inl rfl) hp.1 p757 (by decide) (by decide) (by decide) (by decide) ⟨13, rfl⟩
  have eS : S = 756 := (Nat.succ.inj e757).symm
  subst eS
  rcases hb with e | e | b5
  · subst e
    refine not_perfect_upper _ [UMode.free 2, UMode.exact 1, UMode.free 12, UMode.free 756] hp hd
      ⟨by decide, Nat.le_refl _, rfl, by decide, Nat.le_refl _, by decide, Nat.le_refl _, trivial⟩ ?_ h
    show (2 + 1) * (sg (4 + 1) 1 * ((12 + 1) * ((756 + 1) * 1)))
      < 2 * (2 * ((4 + 1) ^ 1 * (12 * (756 * 1))))
    decide
  · subst e
    have e31 := forced hp hd h (4, 2) (Or.inr (Or.inl rfl)) hp.2.1 p31 (by decide) (by decide) (by decide)
      (by decide) ⟨1, rfl⟩
    exact absurd e31 (by decide)
  · refine not_perfect_lower _ [8, 5, 2, 0] hp hd ⟨Nat.le_refl _, b5, c2, Nat.zero_le d, trivial⟩ ?_ h
    show 2 * (3 ^ 8 * (5 ^ 5 * (13 ^ 2 * (1 * 1)))) < sg 3 8 * (sg 5 5 * (sg 13 2 * (1 * 1)))
    decide

theorem a10_case (c S d : Nat) (hS16 : 16 ≤ S) (c2 : 2 ≤ c) (d1 : 1 ≤ d) (a b : Nat) (a10 : 10 ≤ a) (hb : b = 1 ∨ b = 2 ∨ 5 ≤ b) (hSe : ∃ t, S = 2 * t)
    (hp : primesP (R4 a b c S d)) (hd : distinctP (R4 a b c S d))
    (h : LibDivFun.sig intR 1 (nval (R4 a b c S d)) = 2 * ((nval (R4 a b c S d) : Nat) : Int)) : False := by
  have b2 : b = 1 ∨ 2 ≤ b := by
    rcases hb with e | e | b5
    · exact Or.inl e
    · exact Or.inr (Nat.le_of_eq e.symm)
    · exact Or.inr (Nat.le_trans (by decide) b5)
  cases b2 with
  | inr b2 =>
    refine not_perfect_lower _ [10, 2, 2, 0] hp hd ⟨a10, b2, c2, Nat.zero_le d, trivial⟩ ?_ h
    show 2 * (3 ^ 10 * (5 ^ 2 * (13 ^ 2 * ((S + 1) ^ 0 * 1)))) < sg 3 10 * (sg 5 2 * (sg 13 2 * (sg (S + 1) 0 * 1)))
    show 2 * (3 ^ 10 * (5 ^ 2 * (13 ^ 2 * (1 * 1)))) < sg 3 10 * (sg 5 2 * (sg 13 2 * (1 * 1)))
    decide
  | inl e =>
    subst e
    obtain ⟨t, ht⟩ := hSe
    cases Nat.lt_or_ge t 19 with
    | inl t18 =>
      have hX : S + 1 ≤ 37 := by
        rw [ht]; exact Nat.succ_le_succ (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ t18)) (by decide))
      refine not_perfect_lower _ [10, 1, 2, 1] hp hd ⟨a10, Nat.le_refl _, c2, d1, trivial⟩ ?_ h
      show 2 * (3 ^ 10 * (5 ^ 1 * (13 ^ 2 * ((S + 1) ^ 1 * 1)))) < sg 3 10 * (sg 5 1 * (sg 13 2 * (sg (S + 1) 1 * 1)))
      exact lin4 _ _ _ _ _ _ (2 * 3 ^ 10 * 5 ^ 1 * 13 ^ 2 - sg 3 10 * sg 5 1 * sg 13 2) 37 S (by decide) hX (by decide)
    | inr t19 =>
      cases Nat.lt_or_ge t 20 with
      | inl t19' =>
        have et : t = 19 := Nat.le_antisymm (Nat.le_of_lt_succ t19') t19
        rw [et] at ht
        have e38 : S = 38 := ht
        rw [e38] at hp
        cases hp.2.2.2.1.2 3 ⟨13, rfl⟩ with
        | inl e => exact absurd e (by decide : ¬ (3 : Nat) = 1)
        | inr e => exact absurd e (by decide : ¬ (3 : Nat) = 39)
      | inr t20 =>
        have h40 : 40 ≤ S := by rw [ht]; exact Nat.mul_le_mul_left 2 t20
        refine not_perfect_upper _ [UMode.free 2, UMode.exact 1, UMode.free 12, UMode.free 40] hp hd
          ⟨by decide, Nat.le_refl _, rfl, by decide, Nat.le_refl _, by decide, h40, trivial⟩ ?_ h
        show (2 + 1) * (sg (4 + 1) 1 * ((12 + 1) * ((40 + 1) * 1)))
          < 2 * (2 * ((4 + 1) ^ 1 * (12 * (40 * 1))))
        decide

/-! ### Main theorem -/

/-- **No odd perfect number of the form 3^a 5^b 13^c s^d with s ≥ 17.** -/
theorem no_3_5_13_s (a b c S d : Nat) (hs : LibPrimePow.Prime (S + 1)) (hS16 : 16 ≤ S) (hSe : ∃ t, S = 2 * t)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd1 : 1 ≤ d)
    (h : LibDivFun.sig intR 1 (nval (R4 a b c S d)) = 2 * ((nval (R4 a b c S d) : Nat) : Int)) : False := by
  have hp : primesP (R4 a b c S d) := ⟨LibASigOrdPar.p3, LibAPerfDvd.p5, LibAPerfDvd.p13, hs, trivial⟩
  have hd : distinctP (R4 a b c S d) := LibAOddPerfectNo3.chain_distinct _
    ⟨(by decide : 2 < 4), (by decide : 4 < 12), Nat.lt_of_lt_of_le (by decide : 12 < 16) hS16, trivial⟩
  have ho : oddsP (R4 a b c S d) := ⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨6, rfl⟩, hSe, trivial⟩
  have he := euler_form _ hp hd ho h
  have ne16 : ∀ q, q = S + 1 → q < 17 → False := fun q e hq => by
    rw [e] at hq; exact absurd (Nat.le_of_lt_succ hq) (Nat.not_le_of_gt (Nat.succ_le_succ hS16))
  -- c ≥ 2: c = 1 would put 7 = σ(13)/2 among the primes
  have c2 : 2 ≤ c := by
    cases euler_entry _ he (Or.inr (Or.inr (Or.inl rfl)) : entryP (12, c) (R4 a b c S d)) with
    | inr ev => exact even_pos ev hc
    | inl sp =>
      obtain ⟨t, ht⟩ := sp.2
      have ht' : c = 4 * t + 1 := ht
      cases t with
      | succ t => rw [ht']; exact Nat.le.intro (k := 4 * t + 3) (by lib_nat)
      | zero =>
        have e1 : c = 1 := ht'
        subst e1
        exact (ne16 7 (forced hp hd h (12, 1) (Or.inr (Or.inr (Or.inl rfl))) hp.2.2.1 LibAPerfDvd.p7 (by decide)
          (by decide) (by decide) (by decide) ⟨2, rfl⟩) (by decide)).elim
  -- b ∈ {1, 2} or b ≥ 5
  have hb' : b = 1 ∨ b = 2 ∨ 5 ≤ b := by
    cases euler_entry _ he (Or.inr (Or.inl rfl) : entryP (4, b) (R4 a b c S d)) with
    | inl sp =>
      obtain ⟨t, ht⟩ := sp.2
      have ht' : b = 4 * t + 1 := ht
      cases t with
      | zero => exact Or.inl ht'
      | succ t => exact Or.inr (Or.inr (by rw [ht']; exact Nat.le.intro (k := 4 * t) (by lib_nat)))
    | inr ev =>
      obtain ⟨j, hj⟩ := ev
      have hj' : b = 2 * j := hj
      match j, hj' with
      | 0, e => rw [e] at hb; exact absurd hb (by decide)
      | 1, e => exact Or.inr (Or.inl e)
      | 2, e =>
        have e4 : b = 4 := e
        subst e4
        exact (ne16 11 (forced hp hd h (4, 4) (Or.inr (Or.inl rfl)) hp.2.1 p11 (by decide) (by decide) (by decide)
          (by decide) ⟨71, rfl⟩) (by decide)).elim
      | j + 3, e => exact Or.inr (Or.inr (by rw [e]; exact Nat.le.intro (k := 2 * j + 1) (by lib_nat)))
  -- the exponent of 3
  obtain ⟨ea, _⟩ := LibAOddPerfect371117.euler3 0 rfl he
  obtain ⟨j, hj⟩ := ea
  have hj' : a = 2 * j := hj
  match j, hj' with
  | 0, e => rw [e] at ha; exact absurd ha (by decide)
  | 1, e =>
    have e2 : a = 2 := e
    subst e2
    exact a2_case c S d hS16 c2 hd1 b hb' hSe hp hd h
  | 2, e =>
    have e4 : a = 4 := e
    subst e4
    exact ne16 11 (forced hp hd h (2, 4) (Or.inl rfl) hp.1 p11 (by decide) (by decide) (by decide) (by decide)
      ⟨11, rfl⟩) (by decide)
  | 3, e =>
    have e6 : a = 6 := e
    subst e6
    exact a6_case c S d hS16 c2 hd1 b hb' hp hd h
  | 4, e =>
    have e8 : a = 8 := e
    subst e8
    exact a8_case c S d hS16 c2 hd1 b hb' hp hd h
  | j + 5, e =>
    have a10 : 10 ≤ a := by rw [e]; exact Nat.le.intro (k := 2 * j) (by lib_nat)
    exact a10_case c S d hS16 c2 hd1 a b a10 hb' hSe hp hd h

end LibAOmega4r13

#print axioms LibAOmega4r13.euler_entry
#print axioms LibAOmega4r13.lin4
#print axioms LibAOmega4r13.a2_case
#print axioms LibAOmega4r13.a6_case
#print axioms LibAOmega4r13.a8_case
#print axioms LibAOmega4r13.a10_case
#print axioms LibAOmega4r13.no_3_5_13_s

#print axioms LibAOmega4r13.all_even_entry
#print axioms LibAOmega4r13.memR4
#print axioms LibAOmega4r13.p31
#print axioms LibAOmega4r13.p757
#print axioms LibAOmega4r13.p11
#print axioms LibAOmega4r13.forced
