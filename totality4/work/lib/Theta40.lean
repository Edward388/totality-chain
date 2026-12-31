/-
  lib/Theta40.lean — T46 shared library (G1559e): the genus theta series of discriminant −40 (class number 2),
  the first instance of the general framework ThetaGenus2 with the generic packages PairDiag/RamDiag (k = 5):

      r₁(n) + r₂(n) = 2 Σ_{d ∣ n} χ₋₄₀(d),   r₁(n) − r₂(n) = 2 Σ_{d ∣ n} χ₋₈(d) χ₅(n/d),
      r₁ = #{x² + 10y² = n},  r₂ = #{2x² + 5y² = n},  n > 0.

    data40         the LocalData at every prime (split: Pair packages, inert: Root40, ramified 2 and 5: RamDiag)
    theta40        r₁ + r₂ = 2E(χ₋₄₀, 1)
    theta40D       r₁ − r₂ = 2E(χ₋₈, χ₅)
    r1_formula40   2r₁ = 2E(χ₋₄₀, 1) + 2E(χ₋₈, χ₅)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ThetaGenus2
import lib.RamDiag
import lib.Root40
import lib.Theta8

namespace LibTheta40
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibChi11 LibFormCount LibFormRel LibPairDiag LibComp40 LibRoot40
  LibThetaGenus2

theorem hb1 : ∀ (m : Nat) x y, gd1 5 x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m := gd1_bound 4
theorem hb2 : ∀ (m : Nat) x y, gd2 5 x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m := gd2_bound 4

/-- genus-character values on the residues mod 40 -/
def chkG : Bool := allB 40 (fun r =>
  (!(inL r 1 9 11 19) || (ieq (LibTheta8.F8 (md 8 r) * LibTheta20D.F5 (md 5 r)) 1 && ieq (LibTheta8.F8 (md 8 r) + LibTheta20D.F5 (md 5 r)) 2)) &&
  (!(inL r 7 13 23 37) || (ieq (LibTheta8.F8 (md 8 r) * LibTheta20D.F5 (md 5 r)) 1 && ieq (LibTheta8.F8 (md 8 r) + LibTheta20D.F5 (md 5 r)) (-2))) &&
  (!(ieq (F40 r) (-1)) || (ieq (LibTheta8.F8 (md 8 r) * LibTheta20D.F5 (md 5 r)) (-1) && ieq (LibTheta8.F8 (md 8 r) + LibTheta20D.F5 (md 5 r)) 0)) &&
  (ieq (F40 r) 1 || ieq (F40 r) (-1) || (ieq (F40 r) 0 && (Nat.beq (md 2 r) 0 || Nat.beq (md 5 r) 0))))

set_option maxRecDepth 100000 in
theorem chkG_true : chkG = true := by decide

theorem vals (p : Nat) : LibTheta8.chi8 p = LibTheta8.F8 (md 8 (md 40 p)) ∧ LibTheta20D.chi5 p = LibTheta20D.F5 (md 5 (md 40 p)) := by
  unfold LibTheta8.chi8 LibTheta20D.chi5
  rw [md8_of_md40, md5_of_md40]; exact ⟨rfl, rfl⟩

theorem and4 {a b c d : Bool} (h : (a && b && c && d) = true) : a = true ∧ b = true ∧ c = true ∧ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact Bool.noConfusion h

theorem imp {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  rw [ha] at h; exact h

theorem two_vals {x y : Int} {s : Int} (h : (ieq x 1 && ieq y s) = true) : x = 1 ∧ y = s := by
  obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split h
  exact ⟨eq_of_ieq h1, eq_of_ieq h2⟩

theorem two_vals' {x y : Int} {s : Int} (h : (ieq x (-1) && ieq y s) = true) : x = -1 ∧ y = s := by
  obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split h
  exact ⟨eq_of_ieq h1, eq_of_ieq h2⟩

theorem P2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P5 : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem prime_eq {p q : Nat} (hP : LibPrimePow.Prime p) (hQ : LibPrimePow.Prime q) (d : q ∣ p) : p = q := by
  cases hP.2 q d with
  | inl e => exact absurd (e ▸ hQ.1) (Nat.lt_irrefl 1)
  | inr e => exact e.symm

theorem ndvd5 {p : Nat} (hP : LibPrimePow.Prime p) (h5 : ¬ 5 ∣ p) : ¬ IDv (p : Int) 5 := fun h => by
  have hd : p ∣ 5 := idv_natAbs h
  cases P5.2 p hd with
  | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
  | inr e => exact h5 (by rw [e]; exact ⟨1, rfl⟩)

theorem n2_5 : ¬ 2 ∣ 4 + 1 := fun hd => by
  cases P5.2 2 hd with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)
theorem n5_2 : ¬ 4 + 1 ∣ 2 := fun hd => by
  cases P2.2 5 hd with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)

/-- **Local data at every prime** for (x² + 10y², 2x² + 5y²). -/
theorem data40 (p : Nat) (hP : LibPrimePow.Prime p) : LocalData (gd1 5) (gd2 5) chi40 LibTheta8.chi8 LibTheta20D.chi5 p := by
  obtain ⟨tA, tB, tC, tD⟩ := and4 (allB_spec _ _ chkG_true (md 40 p) (md_lt (by decide) p))
  obtain ⟨v8, v5⟩ := vals p
  rcases LibTheta11.or3 tD with h1 | hm1 | h0
  · have hc : chi40 p = 1 := eq_of_ieq h1
    have h25 := prime_to_10 (n := p) (by rw [hc]; decide)
    have h2' := LibRoot20.ndvd2 hP h25.1
    have h5' := ndvd5 hP h25.2
    obtain ⟨u, v, h | h⟩ := split40 hP hc
    · have hv := two_vals (imp tA (gen1 h h25.1 h25.2))
      exact LocalData.split11 ⟨pairA11 hb1 h hP.1 hP.2 h2' h5'⟩ ⟨pairA22 hb2 h hP.1 hP.2 h2' h5'⟩ hc
        (by rw [v8, v5]; exact hv.1) (by rw [v8, v5]; exact hv.2)
    · have hv := two_vals (imp tB (gen2 h h25.1 h25.2))
      exact LocalData.split12 ⟨pairB12 hb1 hb2 h hP.1 hP.2 h2' h5'⟩ ⟨pairB21 hb1 hb2 h hP.1 hP.2 h2' h5'⟩ hc
        (by rw [v8, v5]; exact hv.1) (by rw [v8, v5]; exact hv.2)
  · have hc : chi40 p = -1 := eq_of_ieq hm1
    have hv := two_vals' (imp tC hm1)
    exact LocalData.inert (inert40_g1 hP hc) (inert40_g2 hP hc) hc (by rw [v8, v5]; exact hv.1) (by rw [v8, v5]; exact hv.2)
  · obtain ⟨_, hd⟩ := LibTwoSqPiQ.and_split h0
    rcases LibGenus20.or2' hd with e | e
    · have e2 := prime_eq hP P2 (dvd_of_md_zero (by rw [md2_of_md40]; exact Nat.eq_of_beq_eq_true e))
      subst e2
      exact LocalData.ramSwap (fun n => LibRamDiag.ram2_diag (kN := 4) n2_5 n) (by decide) (by decide) (by decide)
    · have e5 := prime_eq hP P5 (dvd_of_md_zero (by rw [md5_of_md40]; exact Nat.eq_of_beq_eq_true e))
      subst e5
      exact LocalData.ramSwap (fun n => LibRamDiag.ramk_diag (kN := 4) P5 n5_2 n) (by decide) (by decide) (by decide)

theorem RF1_one : RF (gd1 5) 1 = 2 := by decide
theorem RF2_one : RF (gd2 5) 1 = 0 := by decide

/-- **Genus theta series of discriminant −40.** n > 0 ⇒ #{x² + 10y² = n} + #{2x² + 5y² = n} = 2Σ_{d∣n} χ₋₄₀(d). -/
theorem theta40 {n : Nat} (hn : 0 < n) :
    LibThetaGenus2.R (gd1 5) (gd2 5) n = 2 * LibEisGen.e LibInt.intR chi40 (LibDivFun.one1 LibInt.intR) n :=
  theta_sum hb1 hb2 (gd1_s 5) (gd2_s 5) chi40_cmult RF1_one RF2_one data40 hn

/-- **The genus difference.** n > 0 ⇒ #{x² + 10y² = n} − #{2x² + 5y² = n} = 2Σ_{d∣n} χ₋₈(d)χ₅(n/d). -/
theorem theta40D {n : Nat} (hn : 0 < n) :
    LibThetaGenus2.D (gd1 5) (gd2 5) n = 2 * LibEisGen.e LibInt.intR LibTheta8.chi8 LibTheta20D.chi5 n :=
  theta_diff hb1 hb2 (gd1_s 5) (gd2_s 5) LibTheta8.chi8_cmult LibTheta20D.chi5_cmult RF1_one RF2_one data40 hn

/-- **x² + 10y².** n > 0 ⇒ 2#{x² + 10y² = n} = 2Σχ₋₄₀(d) + 2Σχ₋₈(d)χ₅(n/d). -/
theorem r1_formula40 {n : Nat} (hn : 0 < n) :
    2 * (RF (gd1 5) n : Int) = 2 * LibEisGen.e LibInt.intR chi40 (LibDivFun.one1 LibInt.intR) n
      + 2 * LibEisGen.e LibInt.intR LibTheta8.chi8 LibTheta20D.chi5 n :=
  r1_formula hb1 hb2 (gd1_s 5) (gd2_s 5) chi40_cmult LibTheta8.chi8_cmult LibTheta20D.chi5_cmult RF1_one RF2_one data40 hn

end LibTheta40

#print axioms LibTheta40.data40
#print axioms LibTheta40.theta40
#print axioms LibTheta40.theta40D
#print axioms LibTheta40.r1_formula40

#print axioms LibTheta40.hb1
#print axioms LibTheta40.hb2
#print axioms LibTheta40.chkG_true
#print axioms LibTheta40.vals
#print axioms LibTheta40.and4
#print axioms LibTheta40.imp
#print axioms LibTheta40.two_vals
#print axioms LibTheta40.two_vals'
#print axioms LibTheta40.P2
#print axioms LibTheta40.P5
#print axioms LibTheta40.prime_eq
#print axioms LibTheta40.ndvd5
#print axioms LibTheta40.n2_5
#print axioms LibTheta40.n5_2
#print axioms LibTheta40.RF1_one
#print axioms LibTheta40.RF2_one
