/-
  lib/Theta7.lean — T46 shared library (G1522b): the theta series of x² + xy + 2y² is an Eisenstein series.

    leg7_of_chi    χ₋₇(p) = 1 ⇒ p is a square mod 7
    leg_p7         p = 2(m+1)+1 prime ≠ 7, χ₋₇(p) = 1 ⇒ (7/p) = (−1/p)          (quadratic reciprocity)
    root7          … ⇒ ∃ t, p ∣ t² + t + 2
    chi7_cases     χ₋₇(n) ∈ {1, −1, 0}, χ₋₇(n) = 0 ⇒ 7 ∣ n
    prime_data     2 = N(0, 1) and odd χ = 1 primes split, χ = −1 primes inert, 7 = N(1, −2) ramified
    theta7_half    n > 0 ⇒ RH(n) = Σ_{d ∣ n} χ₋₇(d)
    theta7         n > 0 ⇒ #{(x, y) ∈ ℤ² : x² + xy + 2y² = n} = 2 Σ_{d ∣ n} χ₋₇(d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split7
import lib.Theta3

namespace LibTheta7
open LibMod LibGcd LibEulerCrit LibZp LibIntBox LibNormPiA LibNormPiB LibNormPiF LibChi11 LibSplit7

theorem par_three (n : Nat) : QRChain.par (3 * n) = QRChain.par n := by
  rw [show 3 * n = (n + n) + n by lib_nat, QRChain.par_add, LibQR5.par_double]
  rfl

def chkLeg : Bool := allB 7 (fun r => !(ieq (F7 r) 1) || QRChain.legB 7 r)

theorem chkLeg_true : chkLeg = true := by decide

theorem leg7_of_chi {p : Nat} (hc : chi7 p = 1) : QRChain.legB 7 p = true := by
  have hr : md 7 p < 7 := md_lt (by decide) p
  have hrem : FTAChain.rem 7 p = FTAChain.rem 7 (md 7 p) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, md_md (Nat.succ_pos 6)]
  have e : QRChain.legB 7 p = QRChain.legB 7 (md 7 p) := LibQR11.sqS_congr 7 p (md 7 p) hrem 7
  rw [e]
  have t := allB_spec 7 _ chkLeg_true (md 7 p) hr
  have hi : ieq (F7 (md 7 p)) 1 = true := by
    have : F7 (md 7 p) = 1 := hc
    rw [this]; exact ieq_self 1
  rw [hi] at t
  exact t

variable (m : Nat)

theorem leg_p7 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 7) (hc : chi7 (k m + 1) = 1) :
    QRChain.legB (k m + 1) 7 = !QRChain.par (m + 1) := by
  have ek : k m + 1 = (m + 1) + (m + 1) + 1 := by show 2 * (m + 1) + 1 = _; lib_nat
  have hP : FTAChain.Pr ((m + 1) + (m + 1) + 1) := by
    rw [← ek]; exact LibLLNum.pr_of_prime1 (k m) (Nat.succ_le_succ (Nat.zero_le _)) hp
  have hQ : FTAChain.Pr (3 + 3 + 1) := LibFTAB.pr_of_isPrimeB (by decide)
  have hne' : m + 1 ≠ 3 := fun e => hne (by rw [ek, e])
  have q := QRChain.qr_law (m + 1) 3 hP hQ hne'
  have h7 : QRChain.legB (3 + 3 + 1) ((m + 1) + (m + 1) + 1) = true := by
    rw [← ek]; exact leg7_of_chi hc
  rw [h7, show (m + 1) * 3 = 3 * (m + 1) by lib_nat, par_three] at q
  have q' : QRChain.bx true (QRChain.legB ((m + 1) + (m + 1) + 1) (3 + 3 + 1)) = QRChain.par (m + 1) := by
    cases hb : QRChain.legB ((m + 1) + (m + 1) + 1) (3 + 3 + 1) <;> rw [hb] at q <;> exact q
  rw [LibQR11.bx_true] at q'
  rw [ek, ← q', LibQR11.not_not']

theorem mk7_ne (hne : k m + 1 ≠ 7) : mk (k m) 7 ≠ (znR (k m)).zero := fun e => by
  have h1 := congrArg Subtype.val e
  have h2 : md (k m + 1) 0 = 0 := md_of_lt (pos (k m)) (pos (k m))
  have h0 : md (k m + 1) 7 = 0 := by rw [← h2]; exact h1
  have hd : k m + 1 ∣ 7 := dvd_of_md_zero h0
  have p3 : LibPrimePow.Prime 7 := LibPrimeB.prime_of_isPrimeB (by decide)
  cases p3.2 _ hd with
  | inl e1 => exact Nat.noConfusion (show 2 * (m + 1) = 0 from Nat.succ.inj e1)
  | inr e1 => exact hne e1

theorem sq_neg7 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 7) (hc : chi7 (k m + 1) = 1) :
    ∃ x : Nat, IDv ((k m + 1 : Nat) : Int) ((x : Int) * x + 7) := by
  have hl := LibLegMul.legB_mul m hp (LibLegNeg.mk_ne m) (mk7_ne m hne)
  rw [LibLegNeg.legB_neg_one m hp, leg_p7 m hp hne hc] at hl
  have ht : QRChain.legB (k m + 1) (k m * 7) = true := by
    rw [hl]; cases QRChain.par (m + 1) <;> rfl
  obtain ⟨x, hx⟩ := (QRChain.legB_iff (k m) (k m * 7)).1 ht
  rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at hx
  obtain ⟨c, hc'⟩ := LibThue.idv_of_md hx
  refine ⟨x, c + 7, ?_⟩
  have e1 : ((k m * 7 : Nat) : Int) = ((k m : Nat) : Int) * 7 := rfl
  have e2 : ((k m + 1 : Nat) : Int) = ((k m : Nat) : Int) + 1 := rfl
  have e3 : ((x * x : Nat) : Int) = (x : Int) * x := rfl
  rw [e1, e3] at hc'
  rw [e2] at hc' ⊢
  have : (x : Int) * x = ((k m : Nat) : Int) * 7 + (((k m : Nat) : Int) + 1) * c := by
    rw [← hc']; lib_int
  rw [this]; lib_int

theorem root7 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 7) (hc : chi7 (k m + 1) = 1) :
    ∃ t : Nat, IDv ((k m + 1 : Nat) : Int) ((t : Int) * t + t + 2) := by
  obtain ⟨x, c, hx⟩ := sq_neg7 m hp hne hc
  have hodd : ∃ j, k m + 1 = 2 * j + 1 := ⟨m + 1, rfl⟩
  have h1 : k m + 1 ≠ 1 := fun e => Nat.noConfusion (show 2 * (m + 1) = 0 from Nat.succ.inj e)
  have h2 : k m + 1 ≠ 2 := fun e => Nat.noConfusion (show 2 * m + 1 = 0 from Nat.succ.inj (Nat.succ.inj (by
    show 2 * (m + 1) + 1 = 2; exact e)))
  have hN : ∃ T : Int, IDv ((k m + 1 : Nat) : Int) (T * T + T + 2) := by
    obtain ⟨T, hT | hT⟩ := LibQR11.odd_rep (k m + 1) hodd x
    · refine ⟨T, LibQR11.four_dvd hp h1 h2 (d := c) ?_⟩
      have : 4 * (T * T + T + 2) = (2 * T + 1) * (2 * T + 1) + 7 := by lib_int
      rw [this, hT]; exact hx
    · refine ⟨T, LibQR11.four_dvd hp h1 h2 (d := c + 2 * x + ((k m + 1 : Nat) : Int)) ?_⟩
      have : 4 * (T * T + T + 2) = (2 * T + 1) * (2 * T + 1) + 7 := by lib_int
      rw [this, hT]
      have e : (x + ((k m + 1 : Nat) : Int)) * (x + ((k m + 1 : Nat) : Int)) + 7
          = (x * x + 7) + ((k m + 1 : Nat) : Int) * (2 * x + ((k m + 1 : Nat) : Int)) := by lib_int
      rw [e, hx]; lib_int
  obtain ⟨T, a, ha⟩ := hN
  obtain ⟨tn, b, hb⟩ := res_nat (pos (k m)) T
  refine ⟨tn, a + b * ((tn : Int) + T + 1), ?_⟩
  have e : (tn : Int) * tn + tn + 2 = (T * T + T + 2) + ((tn : Int) - T) * ((tn : Int) + T + 1) := by lib_int
  rw [e, ha, hb]; lib_int

def chkCases : Bool := allB 7 (fun r => ieq (F7 r) 1 || ieq (F7 r) (-1) || (ieq (F7 r) 0 && Nat.beq r 0))

theorem chkCases_true : chkCases = true := by decide

theorem chi7_cases (n : Nat) : chi7 n = 1 ∨ chi7 n = -1 ∨ (chi7 n = 0 ∧ 7 ∣ n) := by
  have hr : md 7 n < 7 := md_lt (by decide) n
  have t := allB_spec 7 _ chkCases_true (md 7 n) hr
  rcases LibTheta11.or3 t with h | h | h
  · exact Or.inl (LibSplit3.ieq_eq h)
  · exact Or.inr (Or.inl (LibSplit3.ieq_eq h))
  · obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split h
    exact Or.inr (Or.inr ⟨LibSplit3.ieq_eq h1, dvd_of_md_zero (Nat.eq_of_beq_eq_true h2)⟩)

theorem prime_eq {q p : Nat} (hq : 1 < q) (hP : LibPrimePow.Prime p) (h : q ∣ p) : p = q := by
  cases hP.2 q h with
  | inl e => exact absurd (e ▸ hq) (Nat.lt_irrefl 1)
  | inr e => exact e.symm

theorem n7_2 : ¬ 7 ∣ 2 := fun hd => by
  have p2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
  cases p2.2 7 hd with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)

theorem prime_data (p : Nat) (hP : LibPrimePow.Prime p) :
    (chi7 p = 1 ∧ (∃ u v : Int, Nf (1 + 1) u v = (p : Int)) ∧ ¬ p ∣ 4 * 1 + 3)
      ∨ (chi7 p = -1 ∧ ∀ x y : Int, IDv (p : Int) (Nf (1 + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
      ∨ (chi7 p = 0 ∧ (∃ u v : Int, Nf (1 + 1) u v = (p : Int)) ∧ ¬ p ∣ 2 ∧ p ∣ 4 * 1 + 3) := by
  have p7 : LibPrimePow.Prime 7 := LibPrimeB.prime_of_isPrimeB (by decide)
  rcases chi7_cases p with hc | hc | ⟨hc, hd⟩
  · have hne : p ≠ 7 := fun e => by rw [e] at hc; exact absurd hc (by decide)
    have n7 : ¬ p ∣ 4 * 1 + 3 := fun h7 => by
      cases p7.2 p h7 with
      | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
      | inr e => exact hne e
    refine Or.inl ⟨hc, ?_, n7⟩
    cases (show p = 2 ∨ ¬ p ∣ 2 from by
      cases e : Nat.beq p 2
      · exact Or.inr (fun hd2 => by
          have p2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
          cases p2.2 p hd2 with
          | inl e1 => exact absurd (e1 ▸ hP.1) (Nat.lt_irrefl 1)
          | inr e1 => rw [e1] at e; exact Bool.noConfusion e)
      · exact Or.inl (Nat.eq_of_beq_eq_true e)) with
    | inl h2 => subst h2; exact ⟨0, 1, rfl⟩
    | inr h2 =>
      have h3 : ¬ p ∣ 3 := fun hd3 => by
        have p3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
        cases p3.2 p hd3 with
        | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
        | inr e => rw [e] at hc; exact absurd hc (by decide)
      obtain ⟨m, hm⟩ := LibTheta11.odd_prime_k hP h2
      have hp1 : LibZp.Prime1 (LibEulerCrit.k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
      obtain ⟨t, ht⟩ := root7 m hp1 (hm ▸ hne) (hm ▸ hc)
      rw [← hm] at ht
      exact pi_of_root7 hP h3 t ht
  · exact Or.inr (Or.inl ⟨hc, inert7 hP hc⟩)
  · have e := prime_eq (q := 7) (by decide) hP hd
    subst e
    exact Or.inr (Or.inr ⟨hc, ⟨1, -2, rfl⟩, n7_2, ⟨1, rfl⟩⟩)

set_option maxRecDepth 100000 in
theorem RH_one : RH 1 1 = 1 := by decide

theorem theta7_half {n : Nat} (hn : 0 < n) :
    (RH 1 n : Int) = LibEisGen.e LibInt.intR chi7 (LibDivFun.one1 LibInt.intR) n :=
  theta_eis 1 chi7 chi7_cmult prime_data RH_one hn

theorem theta7 {n : Nat} (hn : 0 < n) :
    (RZ 1 n : Int) = 2 * LibEisGen.e LibInt.intR chi7 (LibDivFun.one1 LibInt.intR) n := by
  rw [RZ_eq_RH 1 hn, LibTwoSqJacobi.cast_add, theta7_half hn]; lib_int

end LibTheta7

#print axioms LibTheta7.par_three
#print axioms LibTheta7.leg7_of_chi
#print axioms LibTheta7.leg_p7
#print axioms LibTheta7.mk7_ne
#print axioms LibTheta7.sq_neg7
#print axioms LibTheta7.root7
#print axioms LibTheta7.chi7_cases
#print axioms LibTheta7.prime_data
#print axioms LibTheta7.RH_one
#print axioms LibTheta7.theta7_half
#print axioms LibTheta7.theta7

#print axioms LibTheta7.chkLeg_true
#print axioms LibTheta7.chkCases_true
#print axioms LibTheta7.prime_eq
#print axioms LibTheta7.n7_2
