/-
  lib/LindGen.lean — T46 shared library (G2152): the Lind–Reichardt argument for 2w² = u⁴ − P v⁴ with P = 4a + 1 prime,
  2 not a fourth power mod P (residue table), and square roots of 2 and −1 mod P given as witnesses.
  Then there is no integer point with gcd(u, v) = 1.  (P = 17: Lind–Reichardt; also 41, 97, 137, … — see LindInst.)
    rowQ4, tabQ4, quartP   table: 2t⁴ ≡ u⁴ (mod P) ⇒ P ∣ t, u
    sqP_mod_p              p ∣ w (p prime) ⇒ P ≡ y² (mod p)
    p_resP                 odd prime p = 2g + 1 ≠ P, p ∣ w ⇒ p ≡ x² (mod P)   (QRSym.sym_of_even, P ≡ 1 mod 4)
    qr_prodP, w_qrP        every prime factor of |w| is a square mod P ⇒ |w| is
    sq_modP                w ≡ q² (mod P) as integers
    lindP                  **2w² = u⁴ − P v⁴, s u + r v = 1 ⇒ False**
  Lean 4 core only, proofs by hand, no axioms (P is symbolic, so lib_int sees it as an atom).
-/
import lib.Lind17Fin

namespace LibLindGen
open LibGcd LibMod LibNatMod LibNormPiA LibLocalTern LibLegTern LibLegAniso LibLind17 LibLind17QR LibLind17Fin

section
variable (a : Nat)

/-- P = 4a + 1 -/
abbrev PP : Nat := a + a + (a + a) + 1

def rowQ4 (t u : Nat) : Bool :=
  !(Nat.beq ((2 * (t * t * (t * t)) + (a + a + (a + a)) * (u * u * (u * u))) % PP a) 0) ||
    (Nat.beq (t % PP a) 0 && Nat.beq (u % PP a) 0)

def tabQ4 : Bool := allT (fun t => allT (fun u => rowQ4 a t u) (PP a)) (PP a)

def QRP (n : Nat) : Prop := ∃ x : Nat, md (PP a) (x * x) = md (PP a) n

end

theorem PP_pos (a : Nat) : 0 < PP a := Nat.succ_pos _

theorem PP_cast (a : Nat) : ((PP a : Nat) : Int) = ((a + a + (a + a) : Nat) : Int) + 1 := rfl

/-- **2t⁴ ≡ u⁴ (mod P) ⇒ P ∣ t, u** (from the table). -/
theorem quartP {a : Nat} (ht : tabQ4 a = true) {t u : Int}
    (h : IDv ((PP a : Nat) : Int) (2 * (t * t * (t * t)) - u * u * (u * u))) :
    IDv ((PP a : Nat) : Int) t ∧ IDv ((PP a : Nat) : Int) u := by
  have hp := PP_pos a
  obtain ⟨kt, x, hx, et⟩ := int_rem hp t
  obtain ⟨ku, y, hy, eu⟩ := int_rem hp u
  have gt := cg_of_rem et
  have gu := cg_of_rem eu
  have hred : Cg (PP a) (2 * (t * t * (t * t)) + ((a + a + (a + a) : Nat) : Int) * (u * u * (u * u)))
      (((2 * (x * x * (x * x)) + (a + a + (a + a)) * (y * y * (y * y)) : Nat) : Int)) := by
    show Cg (PP a) _ ((2 : Int) * ((x : Int) * (x : Int) * ((x : Int) * (x : Int)))
      + ((a + a + (a + a) : Nat) : Int) * ((y : Int) * (y : Int) * ((y : Int) * (y : Int))))
    exact cg_add (cg_mul (cg_refl _ 2) (cg_mul (cg_mul gt gt) (cg_mul gt gt)))
      (cg_mul (cg_refl _ _) (cg_mul (cg_mul gu gu) (cg_mul gu gu)))
  have hN : IDv ((PP a : Nat) : Int) (2 * (t * t * (t * t)) + ((a + a + (a + a) : Nat) : Int) * (u * u * (u * u))) := by
    obtain ⟨c, hc⟩ := h
    refine ⟨c + u * u * (u * u), ?_⟩
    rw [PP_cast] at hc ⊢
    generalize ((a + a + (a + a) : Nat) : Int) = A at hc ⊢
    have e : 2 * (t * t * (t * t)) + A * (u * u * (u * u)) = (2 * (t * t * (t * t)) - u * u * (u * u)) + (A + 1) * (u * u * (u * u)) := by lib_int
    rw [e, hc]; lib_int
  have h0 := LibLocalTern.beq_of_eq (mod_zero hp (quart17.idv_sub_cg hred hN))
  have hrow := allT_spec _ _ (allT_spec _ _ ht x hx) y hy
  unfold rowQ4 at hrow
  rw [h0] at hrow
  have hb : (Nat.beq (x % PP a) 0 && Nat.beq (y % PP a) 0) = true := hrow
  exact ⟨idv_trans_cg ⟨1, by lib_int⟩ gt (idv_of_mod hp (LibMod.beq_true (and_l hb))),
    idv_trans_cg ⟨1, by lib_int⟩ gu (idv_of_mod hp (LibMod.beq_true (and_r hb)))⟩

theorem two_le_PP {a : Nat} (hPr : FTAChain.Pr (PP a)) : 2 ≤ PP a := by
  obtain ⟨⟨j, hj⟩, _⟩ := hPr
  rw [hj]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))

/-- p ∣ w, gcd(u, v) = 1 ⇒ p ∤ v (any prime p, symbolic P) -/
theorem not_dvd_vP {P p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp2 : 2 ≤ p) {u v w s r : Int}
    (huv : s * u + r * v = 1) (e : 2 * (w * w) = u * u * (u * u) - (P : Int) * (v * v * (v * v)))
    (hw : IDv (p : Int) w) : ¬ IDv (p : Int) v := fun ⟨v1, hv⟩ => by
  obtain ⟨w1, hw1⟩ := hw
  have hu4 : IDv (p : Int) (u * u * (u * u)) := ⟨2 * (p : Int) * (w1 * w1) + (P : Int) * ((p : Int) * (p : Int) * (p : Int)) * (v1 * v1 * (v1 * v1)), by
    have e2 : u * u * (u * u) = 2 * (w * w) + (P : Int) * (v * v * (v * v)) := by rw [e]; lib_int
    rw [e2, hw1, hv]; lib_int⟩
  exact prim_contra hp2 (S := u) (R := v) (u := s) (v := r) huv (dvd_pow4P hP hu4) ⟨v1, hv⟩

/-- **P is a square mod p** for a prime p ∣ w. -/
theorem sqP_mod_p {P p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp2 : 2 ≤ p) {u v w s r : Int}
    (huv : s * u + r * v = 1) (e : 2 * (w * w) = u * u * (u * u) - (P : Int) * (v * v * (v * v)))
    (hw : IDv (p : Int) w) : ∃ y : Nat, md p (y * y) = md p P := by
  have hp : 0 < p := Nat.lt_of_lt_of_le (by decide) hp2
  have hnv := not_dvd_vP hP hp2 huv e hw
  obtain ⟨k, ρ, hρ, hv⟩ := int_rem hp v
  cases ρ with
  | zero => exact absurd ⟨k, by rw [hv]; show (p : Int) * k + 0 = _; lib_int⟩ hnv
  | succ ρ =>
    obtain ⟨i, j, hij⟩ := inv_of_rem hP (Nat.succ_pos ρ) hρ
    have h1 : i * v - 1 = (p : Int) * (i * k - j) := by
      generalize ((ρ + 1 : Nat) : Int) = R at hv hij
      rw [hv, ← hij]; lib_int
    obtain ⟨w1, hw1⟩ := hw
    have hT : IDv (p : Int) ((u * u * (i * i)) * (u * u * (i * i)) - (P : Int)) := by
      refine ⟨i * i * (i * i) * 2 * (p : Int) * (w1 * w1) + (P : Int) * (i * k - j) * (i * v + 1) * (i * v * (i * v) + 1), ?_⟩
      have e4 : (u * u * (i * i)) * (u * u * (i * i)) - (P : Int)
          = i * i * (i * i) * (u * u * (u * u) - (P : Int) * (v * v * (v * v))) + (P : Int) * (i * v - 1) * (i * v + 1) * (i * v * (i * v) + 1) := by lib_int
      rw [e4, ← e, h1, hw1]; lib_int
    obtain ⟨kT, y, _, eT⟩ := int_rem hp (u * u * (i * i))
    refine ⟨y, cg_md hp ?_⟩
    obtain ⟨c, hc⟩ := cg_mul (cg_of_rem eT) (cg_of_rem eT)
    obtain ⟨c2, hc2⟩ := hT
    exact ⟨c2 - c, by
      show (y : Int) * (y : Int) - (P : Int) = _
      have e6 : (y : Int) * (y : Int) - (P : Int) = ((u * u * (i * i)) * (u * u * (i * i)) - (P : Int))
          - ((u * u * (i * i)) * (u * u * (i * i)) - (y : Int) * (y : Int)) := by lib_int
      rw [e6, hc2, hc]; lib_int⟩

/-- **An odd prime p ≠ P dividing w is a square mod P.** -/
theorem p_resP {a g : Nat} (hPr : FTAChain.Pr (PP a)) (hP : ∀ d, d ∣ g + g + 1 → d = 1 ∨ d = g + g + 1) (hg : 1 ≤ g)
    (hne : a + a ≠ g) {u v w s r : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - ((PP a : Nat) : Int) * (v * v * (v * v)))
    (hw : IDv ((g + g + 1 : Nat) : Int) w) : QRP a (g + g + 1) := by
  have hp2 : 2 ≤ g + g + 1 := Nat.succ_le_succ (Nat.le_trans hg (LibMod.le_add_l g g))
  obtain ⟨y, hy⟩ := sqP_mod_p hP hp2 huv e hw
  have hPrq : FTAChain.Pr (g + g + 1) := by
    obtain ⟨j, hj⟩ := LibNatSub.le_ex hg
    refine ⟨⟨g + j, by rw [hj]; lib_nat⟩, fun d ⟨q, hq⟩ => hP d ⟨q, by rw [hq]; lib_nat⟩⟩
  have hq : ∃ y, FTAChain.rem (g + g + 1) (y * y) = FTAChain.rem (g + g + 1) (a + a + (a + a) + 1) := by
    refine ⟨y, ?_⟩
    rw [show g + g + 1 = (g + g) + 1 from rfl, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md]
    exact hy
  obtain ⟨x, hx⟩ := (LibQRSym.sym_of_even a g hPr hPrq hne).2 hq
  refine ⟨x, ?_⟩
  have e1 := hx
  rw [show a + a + (a + a) + 1 = (a + a + (a + a)) + 1 from rfl, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at e1
  exact e1

theorem qr_mulP {a x y : Nat} (ha : QRP a x) (hb : QRP a y) : QRP a (x * y) := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨s * t, ?_⟩
  have hp := PP_pos a
  rw [show s * t * (s * t) = (s * s) * (t * t) by lib_nat, md_mul hp, hs, ht, ← md_mul hp]

theorem qr_prodP (a : Nat) : ∀ N n, n ≤ N → 0 < n → (∀ q, LibPrimePow.Prime q → q ∣ n → QRP a q) → QRP a n
  | 0, n, hN, hn, _ => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn, hq => by
    cases Nat.lt_or_ge n 2 with
    | inl h1 =>
      have : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h1) hn
      exact ⟨1, by rw [this]⟩
    | inr h2 =>
      obtain ⟨q, hqP, ⟨k, hk⟩⟩ := LibPrimePow.exists_prime_dvd n n (Nat.le_refl n) h2
      have hk0 := pos_of_mul hn hk
      have hlt := lt_of_mul hqP.1 hk0 hk
      have hkN : k ≤ N := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)
      have hqk : QRP a k := qr_prodP a N k hkN hk0 (fun q' hq' hd => hq q' hq' (dvd_trans' hd ⟨q, by rw [hk]; lib_nat⟩))
      rw [hk]
      exact qr_mulP (hq q hqP ⟨k, hk⟩) hqk

/-- **Every prime factor of |w| is a square mod P.** -/
theorem w_qrP {a : Nat} (hPr : FTAChain.Pr (PP a)) (h2 : QRP a 2) {u v w s r : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - ((PP a : Nat) : Int) * (v * v * (v * v))) :
    ∀ q, LibPrimePow.Prime q → q ∣ w.natAbs → QRP a q := fun q hq hd => by
  have hP2 : 2 ≤ PP a := two_le_PP hPr
  have hPP : ∀ d, d ∣ PP a → d = 1 ∨ d = PP a := fun d ⟨c, hc⟩ => hPr.2 d ⟨c, by rw [hc]; lib_nat⟩
  cases Nat.decEq q 2 with
  | isTrue h => rw [h]; exact h2
  | isFalse h =>
    obtain ⟨g, hg, hg1⟩ := odd_of_prime hq h
    have hw : IDv ((g + g + 1 : Nat) : Int) w := by rw [← hg]; exact natAbs_idv hd
    have hne : a + a ≠ g := fun h8 => by
      rw [← h8] at hw
      exact w_notP hPP hP2 huv e hw
    rw [hg]
    exact p_resP hPr (by rw [← hg]; exact hq.2) hg1 hne huv e hw

/-- **w is a square mod P (as an integer congruence)**, using a square root i of −1 mod P. -/
theorem sq_modP {a : Nat} (hPr : FTAChain.Pr (PP a)) (h2 : QRP a 2) {i : Nat}
    (hi : md (PP a) (i * i) = md (PP a) (a + a + (a + a))) {u v w s r : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - ((PP a : Nat) : Int) * (v * v * (v * v))) :
    ∃ q k : Int, w = q * q + ((PP a : Nat) : Int) * k := by
  have hp := PP_pos a
  have hP2 : 2 ≤ PP a := two_le_PP hPr
  have hPP : ∀ d, d ∣ PP a → d = 1 ∨ d = PP a := fun d ⟨c, hc⟩ => hPr.2 d ⟨c, by rw [hc]; lib_nat⟩
  have hw0 : 0 < w.natAbs := by
    cases hw : w.natAbs with
    | zero =>
      exfalso; apply w_notP hPP hP2 huv e
      exact ⟨0, by
        cases w with
        | ofNat n => have : n = 0 := hw; rw [this]; rfl
        | negSucc n => exact Nat.noConfusion hw⟩
    | succ n => exact Nat.succ_pos n
  obtain ⟨x, hx⟩ := qr_prodP a w.natAbs w.natAbs (Nat.le_refl _) hw0 (w_qrP hPr h2 huv e)
  -- naturals with equal remainders are congruent
  have cg_of_md : ∀ {A B : Nat}, md (PP a) A = md (PP a) B → ∃ c : Int, (A : Int) - (B : Int) = ((PP a : Nat) : Int) * c := by
    intro A B hAB
    have sA := spec (PP a) A
    have sB := spec (PP a) B
    rw [hAB] at sA
    refine ⟨((dv (PP a) A : Nat) : Int) - ((dv (PP a) B : Nat) : Int), ?_⟩
    have eA : (A : Int) = ((PP a : Nat) : Int) * ((dv (PP a) A : Nat) : Int) + ((md (PP a) B : Nat) : Int) :=
      congrArg (fun t : Nat => (t : Int)) sA
    have eB : (B : Int) = ((PP a : Nat) : Int) * ((dv (PP a) B : Nat) : Int) + ((md (PP a) B : Nat) : Int) :=
      congrArg (fun t : Nat => (t : Int)) sB
    rw [eA, eB]; lib_int
  obtain ⟨c, hcc⟩ := cg_of_md hx
  cases w with
  | ofNat n =>
    refine ⟨(x : Int), -c, ?_⟩
    have e1 : ((x * x : Nat) : Int) = (x : Int) * (x : Int) := rfl
    have e2 : ((Int.ofNat n).natAbs : Int) = Int.ofNat n := rfl
    rw [e1, e2] at hcc
    generalize Int.ofNat n = W at hcc ⊢
    generalize ((PP a : Nat) : Int) = P at hcc ⊢
    rw [show W = (x : Int) * (x : Int) - ((x : Int) * (x : Int) - W) by lib_int, hcc]; lib_int
  | negSucc n =>
    -- i² = −1 + P·d
    obtain ⟨d, hd⟩ := cg_of_md hi
    refine ⟨(i : Int) * (x : Int), c - (x : Int) * (x : Int) * d - (x : Int) * (x : Int), ?_⟩
    have e1 : ((x * x : Nat) : Int) = (x : Int) * (x : Int) := rfl
    have e3 : ((i * i : Nat) : Int) = (i : Int) * (i : Int) := rfl
    have e2 : ((Int.negSucc n).natAbs : Int) = -(Int.negSucc n) := by
      show ((n + 1 : Nat) : Int) = -(Int.negSucc n)
      rw [← LibIntBox.negSucc_eq]; show (n : Int) + 1 = -(-((n : Int) + 1)); lib_int
    rw [e1, e2] at hcc
    rw [e3] at hd
    have e4 : ((a + a + (a + a) : Nat) : Int) = ((PP a : Nat) : Int) - 1 := by rw [PP_cast]; lib_int
    rw [e4] at hd
    generalize Int.negSucc n = W at hcc ⊢
    generalize ((PP a : Nat) : Int) = P at hcc hd ⊢
    -- W = −x² + P c,  i² = P − 1 + P d
    have hW : W = -((x : Int) * (x : Int)) + P * c := by
      rw [show W = -((x : Int) * (x : Int)) + ((x : Int) * (x : Int) - -W) by lib_int, hcc]
    have hI : (i : Int) * (i : Int) = P - 1 + P * d := by
      rw [show (i : Int) * (i : Int) = ((i : Int) * (i : Int) - (P - 1)) + (P - 1) by lib_int, hd]; lib_int
    rw [hW, show (i : Int) * (x : Int) * ((i : Int) * (x : Int)) = ((i : Int) * (i : Int)) * ((x : Int) * (x : Int)) by lib_int, hI]
    lib_int

/-- **The generalized Lind–Reichardt curve 2w² = u⁴ − P v⁴ has no primitive integer point.** -/
theorem lindP {a : Nat} (hPr : FTAChain.Pr (PP a)) (ht : tabQ4 a = true) (h2 : QRP a 2) {i : Nat}
    (hi : md (PP a) (i * i) = md (PP a) (a + a + (a + a))) {u v w s r : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - ((PP a : Nat) : Int) * (v * v * (v * v))) : False := by
  have hP2 : 2 ≤ PP a := two_le_PP hPr
  have hPP : ∀ d, d ∣ PP a → d = 1 ∨ d = PP a := fun d ⟨c, hc⟩ => hPr.2 d ⟨c, by rw [hc]; lib_nat⟩
  obtain ⟨q, k, hq⟩ := sq_modP hPr h2 hi huv e
  exact finalP hPP hP2 (fun _ _ h => quartP ht h) huv e hq

end LibLindGen

#print axioms LibLindGen.quartP
#print axioms LibLindGen.not_dvd_vP
#print axioms LibLindGen.sqP_mod_p
#print axioms LibLindGen.p_resP
#print axioms LibLindGen.qr_prodP
#print axioms LibLindGen.w_qrP
#print axioms LibLindGen.sq_modP
#print axioms LibLindGen.lindP

#print axioms LibLindGen.PP_pos
#print axioms LibLindGen.PP_cast
#print axioms LibLindGen.two_le_PP
#print axioms LibLindGen.qr_mulP
