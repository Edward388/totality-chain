/-
  lib/Theta15.lean — T46 shared library (G1557d): the genus theta series of discriminant −15 (class number 2,
  odd discriminant with an xy term), an instance of ThetaGenus2:

      r₁(n) + r₂(n) = 2 Σ_{d ∣ n} χ₋₁₅(d),   r₁(n) − r₂(n) = 2 Σ_{d ∣ n} χ₋₃(d) χ₅(n/d),
      r₁ = #{x² + xy + 4y² = n},  r₂ = #{2x² + xy + 2y² = n},  n > 0.

    data15         the LocalData at every prime (split: Pair15A / Pair15B / Pair15Two at p = 2, inert: Root15,
                   ramified 3 and 5: Ram15)
    theta15        r₁ + r₂ = 2E(χ₋₁₅, 1)
    theta15D       r₁ − r₂ = 2E(χ₋₃, χ₅)
    r1_formula15   2r₁ = 2E(χ₋₁₅, 1) + 2E(χ₋₃, χ₅)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ThetaGenus2
import lib.Ram15
import lib.Pair15Two
import lib.Theta24D
import lib.Theta40

namespace LibTheta15
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibChi11 LibFormCount LibFormRel LibSplit15 LibComp15 LibRoot15
  LibPair15A LibPair15B LibPair15Two LibRam15 LibThetaGenus2

/-- genus-character values on the residues mod 15 -/
def chkG : Bool := allB 15 (fun r =>
  (!(inL2 r 1 4) || (ieq (LibTheta24D.F3 (md 3 r) * LibTheta20D.F5 (md 5 r)) 1 && ieq (LibTheta24D.F3 (md 3 r) + LibTheta20D.F5 (md 5 r)) 2)) &&
  (!(inL2 r 2 8) || (ieq (LibTheta24D.F3 (md 3 r) * LibTheta20D.F5 (md 5 r)) 1 && ieq (LibTheta24D.F3 (md 3 r) + LibTheta20D.F5 (md 5 r)) (-2))) &&
  (!(ieq (F15 r) (-1)) || (ieq (LibTheta24D.F3 (md 3 r) * LibTheta20D.F5 (md 5 r)) (-1) && ieq (LibTheta24D.F3 (md 3 r) + LibTheta20D.F5 (md 5 r)) 0)) &&
  (ieq (F15 r) 1 || ieq (F15 r) (-1) || (ieq (F15 r) 0 && (Nat.beq (md 3 r) 0 || Nat.beq (md 5 r) 0))))

set_option maxRecDepth 100000 in
theorem chkG_true : chkG = true := by decide

theorem vals (p : Nat) : LibTheta24D.chim3 p = LibTheta24D.F3 (md 3 (md 15 p)) ∧ LibTheta20D.chi5 p = LibTheta20D.F5 (md 5 (md 15 p)) := by
  unfold LibTheta24D.chim3 LibTheta20D.chi5
  rw [md3_of_md15, md5_of_md15]; exact ⟨rfl, rfl⟩

theorem prime_eq {p q : Nat} (hP : LibPrimePow.Prime p) (hQ : LibPrimePow.Prime q) (d : q ∣ p) : p = q := by
  cases hP.2 q d with
  | inl e => exact absurd (e ▸ hQ.1) (Nat.lt_irrefl 1)
  | inr e => exact e.symm

theorem ndvd_small {p q : Nat} (hP : LibPrimePow.Prime p) (hQ : LibPrimePow.Prime q) (hq : ¬ q ∣ p) : ¬ p ∣ q := fun hd => by
  cases hQ.2 p hd with
  | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
  | inr e => exact hq (by rw [← e]; exact ⟨1, by lib_nat⟩)

theorem dec2 (p : Nat) : 2 ∣ p ∨ ¬ 2 ∣ p := by
  cases e : Nat.beq (md 2 p) 0
  · exact Or.inr (fun hd => by rw [md_zero_of_dvd (by decide) hd] at e; exact Bool.noConfusion e)
  · exact Or.inl (dvd_of_md_zero (Nat.eq_of_beq_eq_true e))

/-- **Local data at every prime** for (x² + xy + 4y², 2x² + xy + 2y²). -/
theorem data15 (p : Nat) (hP : LibPrimePow.Prime p) : LocalData f1 f2 chi15 LibTheta24D.chim3 LibTheta20D.chi5 p := by
  obtain ⟨tA, tB, tC, tD⟩ := LibTheta40.and4 (allB_spec _ _ chkG_true (md 15 p) (md_lt (by decide) p))
  obtain ⟨v3, v5⟩ := vals p
  rcases LibTheta11.or3 tD with h1 | hm1 | h0
  · have hc : chi15 p = 1 := eq_of_ieq h1
    have h35 := prime_to_15 (n := p) (by rw [hc]; decide)
    have h3' := ndvd_small hP LibSplit15.P3 h35.1
    have h5' := ndvd_small hP LibSplit15.P5 h35.2
    obtain ⟨u, v, h | h⟩ := split15 hP hc
    · have h2 : ¬ 2 ∣ p := fun hd => by
        have e := prime_eq hP LibRoot15.P2 hd
        subst e
        exact not_both h (show f2 1 0 = ((2 : Nat) : Int) from LibPair15Two.hp) h35.1 h35.2
      have h2' := LibRoot20.ndvd2 hP h2
      have hv := LibTheta40.two_vals (LibTheta40.imp tA (gen1 h h35.1 h35.2))
      exact LocalData.split11 ⟨pairA11 h hP.1 hP.2 h3' h5'⟩ ⟨pairA22 h hP.1 hP.2 h2' h3' h5'⟩ hc
        (by rw [v3, v5]; exact hv.1) (by rw [v3, v5]; exact hv.2)
    · have hv := LibTheta40.two_vals (LibTheta40.imp tB (gen2 h h35.1 h35.2))
      cases dec2 p with
      | inl hd =>
        have e := prime_eq hP LibRoot15.P2 hd
        subst e
        exact LocalData.split12 ⟨pairT12⟩ ⟨pairT21⟩ hc (by decide) (by decide)
      | inr h2 =>
        have h2' := LibRoot20.ndvd2 hP h2
        exact LocalData.split12 ⟨pairB12 h hP.1 hP.2 h2' h3' h5'⟩ ⟨pairB21 h hP.1 hP.2 h2' h3' h5'⟩ hc
          (by rw [v3, v5]; exact hv.1) (by rw [v3, v5]; exact hv.2)
  · have hc : chi15 p = -1 := eq_of_ieq hm1
    have hv := LibTheta40.two_vals' (LibTheta40.imp tC hm1)
    exact LocalData.inert (inert15_f1 hP hc) (inert15_f2 hP hc) hc (by rw [v3, v5]; exact hv.1) (by rw [v3, v5]; exact hv.2)
  · obtain ⟨_, hd⟩ := LibTwoSqPiQ.and_split h0
    rcases LibGenus20.or2' hd with e | e
    · have e3 := prime_eq hP LibSplit15.P3 (dvd_of_md_zero (by rw [md3_of_md15]; exact Nat.eq_of_beq_eq_true e))
      subst e3
      exact LocalData.ramSwap (fun n => ram3 n) (by decide) (by decide) (by decide)
    · have e5 := prime_eq hP LibSplit15.P5 (dvd_of_md_zero (by rw [md5_of_md15]; exact Nat.eq_of_beq_eq_true e))
      subst e5
      exact LocalData.ramSwap (fun n => ram5 n) (by decide) (by decide) (by decide)

theorem RF1_one : RF f1 1 = 2 := by decide
theorem RF2_one : RF f2 1 = 0 := by decide

/-- **Genus theta series of discriminant −15.** n > 0 ⇒ #{x² + xy + 4y² = n} + #{2x² + xy + 2y² = n} = 2Σ_{d∣n} χ₋₁₅(d). -/
theorem theta15 {n : Nat} (hn : 0 < n) :
    LibThetaGenus2.R f1 f2 n = 2 * LibEisGen.e LibInt.intR chi15 (LibDivFun.one1 LibInt.intR) n :=
  theta_sum f1_bound f2_bound f1_s f2_s chi15_cmult RF1_one RF2_one data15 hn

/-- **The genus difference.** n > 0 ⇒ #{x² + xy + 4y² = n} − #{2x² + xy + 2y² = n} = 2Σ_{d∣n} χ₋₃(d)χ₅(n/d). -/
theorem theta15D {n : Nat} (hn : 0 < n) :
    LibThetaGenus2.D f1 f2 n = 2 * LibEisGen.e LibInt.intR LibTheta24D.chim3 LibTheta20D.chi5 n :=
  theta_diff f1_bound f2_bound f1_s f2_s LibTheta24D.chim3_cmult LibTheta20D.chi5_cmult RF1_one RF2_one data15 hn

/-- **x² + xy + 4y².** n > 0 ⇒ 2#{x² + xy + 4y² = n} = 2Σχ₋₁₅(d) + 2Σχ₋₃(d)χ₅(n/d). -/
theorem r1_formula15 {n : Nat} (hn : 0 < n) :
    2 * (RF f1 n : Int) = 2 * LibEisGen.e LibInt.intR chi15 (LibDivFun.one1 LibInt.intR) n
      + 2 * LibEisGen.e LibInt.intR LibTheta24D.chim3 LibTheta20D.chi5 n :=
  r1_formula f1_bound f2_bound f1_s f2_s chi15_cmult LibTheta24D.chim3_cmult LibTheta20D.chi5_cmult RF1_one RF2_one data15 hn

end LibTheta15

#print axioms LibTheta15.chkG_true
#print axioms LibTheta15.data15
#print axioms LibTheta15.theta15
#print axioms LibTheta15.theta15D
#print axioms LibTheta15.r1_formula15

#print axioms LibTheta15.vals
#print axioms LibTheta15.prime_eq
#print axioms LibTheta15.ndvd_small
#print axioms LibTheta15.dec2
#print axioms LibTheta15.RF1_one
#print axioms LibTheta15.RF2_one
