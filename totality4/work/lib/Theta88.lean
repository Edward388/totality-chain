/-
  lib/Theta88.lean — T46 shared library (G1574c): the genus theta series of discriminant −88 (class number 2):

      r₁(n) + r₂(n) = 2 Σ_{d ∣ n} χ₋₈₈(d),   r₁(n) − r₂(n) = 2 Σ_{d ∣ n} χ₈(d) χ₋₁₁(n/d),
      r₁ = #{x² + 22y² = n},  r₂ = #{2x² + 11y² = n},  n > 0.

    data88         the LocalData at every prime (split: PairDiag, inert: Root88, ramified 2 and 11: RamDiag)
    theta88        r₁ + r₂ = 2E(χ₋₈₈, 1)
    theta88D       r₁ − r₂ = 2E(χ₈, χ₋₁₁)
    r1_formula88   2r₁ = 2E(χ₋₈₈, 1) + 2E(χ₈, χ₋₁₁)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ThetaGenus2
import lib.RamDiag
import lib.Root88
import lib.Theta40

namespace LibTheta88
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibChi11 LibFormCount LibFormRel LibPairDiag LibRoot88
  LibThetaGenus2

theorem hb1 : ∀ (m : Nat) x y, gd1 11 x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m := gd1_bound 10
theorem hb2 : ∀ (m : Nat) x y, gd2 11 x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m := gd2_bound 10

/-- residues mod 88: χ₋₈₈ = −1 forces ψ₁ + ψ₂ = 0, and χ₋₈₈ ∈ {1, −1} unless 2 or 11 divides -/
def chkG : Bool := allB 88 (fun r =>
  (!(ieq (LibTheta24D.F8 (md 8 r) * LibChi11.F11 (md 11 r)) (-1)) || ieq (LibTheta24D.F8 (md 8 r) + LibChi11.F11 (md 11 r)) 0) &&
  (ieq (LibTheta24D.F8 (md 8 r) * LibChi11.F11 (md 11 r)) 1 || ieq (LibTheta24D.F8 (md 8 r) * LibChi11.F11 (md 11 r)) (-1) ||
    (Nat.beq (md 2 r) 0 || Nat.beq (md 11 r) 0)))

set_option maxRecDepth 100000 in
theorem chkG_true : chkG = true := by decide

theorem vals (p : Nat) : LibTheta24D.chi8 p = LibTheta24D.F8 (md 8 (md 88 p)) ∧ LibChi11.chi11 p = LibChi11.F11 (md 11 (md 88 p)) := by
  unfold LibTheta24D.chi8 LibChi11.chi11
  rw [← LibRoot15.md_of_md_mul 8 11 p (by decide), ← LibRoot15.md_of_md_mul 11 8 p (by decide)]; exact ⟨rfl, rfl⟩

theorem nidv {p q : Nat} (hP : LibPrimePow.Prime p) (hQ : LibPrimePow.Prime q) (hq : ¬ q ∣ p) :
    ¬ IDv (p : Int) ((q : Nat) : Int) := fun h => LibTheta15.ndvd_small hP hQ hq (idv_natAbs h)

theorem n2_11 : ¬ 2 ∣ 10 + 1 := LibSplit88.ndm (q := 2) (n := 11) (by decide) (by decide)
theorem n11_2 : ¬ 10 + 1 ∣ 2 := LibSplit88.ndm (q := 11) (n := 2) (by decide) (by decide)

/-- **Local data at every prime** for (x² + 22y², 2x² + 11y²). -/
theorem data88 (p : Nat) (hP : LibPrimePow.Prime p) :
    LocalData (gd1 11) (gd2 11) chi88 LibTheta24D.chi8 LibChi11.chi11 p := by
  obtain ⟨tA, tB⟩ := LibTwoSqPiQ.and_split (allB_spec _ _ chkG_true (md 88 p) (md_lt (by decide) p))
  obtain ⟨v8, v11⟩ := vals p
  have ec : chi88 p = LibTheta24D.F8 (md 8 (md 88 p)) * LibChi11.F11 (md 11 (md 88 p)) := by
    unfold chi88; rw [v8, v11]
  rcases LibTheta11.or3 tB with h1 | hm1 | h0
  · have hc : chi88 p = 1 := by rw [ec]; exact eq_of_ieq h1
    have h211 := prime_to_22 (n := p) (by rw [hc]; decide)
    have h2' := LibRoot20.ndvd2 hP h211.1
    have h11' : ¬ IDv (p : Int) 11 := nidv hP LibSplit88.P11 h211.2
    obtain ⟨u, v, h | h⟩ := split88 hP hc
    · obtain ⟨e8, e11⟩ := gen1 h h211.1 h211.2
      exact LocalData.split11 ⟨pairA11 hb1 h hP.1 hP.2 h2' h11'⟩ ⟨pairA22 hb2 h hP.1 hP.2 h2' h11'⟩ hc
        (by rw [e8, e11]; decide) (by rw [e8, e11]; decide)
    · obtain ⟨e8, e11⟩ := gen2 h h211.1 h211.2
      exact LocalData.split12 ⟨pairB12 hb1 hb2 h hP.1 hP.2 h2' h11'⟩ ⟨pairB21 hb1 hb2 h hP.1 hP.2 h2' h11'⟩ hc
        (by rw [e8, e11]; decide) (by rw [e8, e11]; decide)
  · have hc : chi88 p = -1 := by rw [ec]; exact eq_of_ieq hm1
    have hs := eq_of_ieq (LibTheta40.imp tA hm1)
    exact LocalData.inert (inert88_g1 hP hc) (inert88_g2 hP hc) hc hc (by rw [v8, v11]; exact hs)
  · rcases LibGenus20.or2' h0 with e | e
    · have e2 := LibTheta40.prime_eq hP LibTheta40.P2 (dvd_of_md_zero (by rw [LibRoot15.md_of_md_mul 2 44 p (by decide)]; exact Nat.eq_of_beq_eq_true e))
      subst e2
      exact LocalData.ramSwap (fun n => LibRamDiag.ram2_diag (kN := 10) n2_11 n) (by decide) (by decide) (by decide)
    · have e11 := LibTheta40.prime_eq hP LibSplit88.P11 (dvd_of_md_zero (by rw [LibRoot15.md_of_md_mul 11 8 p (by decide)]; exact Nat.eq_of_beq_eq_true e))
      subst e11
      exact LocalData.ramSwap (fun n => LibRamDiag.ramk_diag (kN := 10) LibSplit88.P11 n11_2 n) (by decide) (by decide) (by decide)

theorem RF1_one : RF (gd1 11) 1 = 2 := by decide
theorem RF2_one : RF (gd2 11) 1 = 0 := by decide

/-- **Genus theta series of discriminant −88.** n > 0 ⇒ #{x² + 22y² = n} + #{2x² + 11y² = n} = 2Σ_{d∣n} χ₋₈₈(d). -/
theorem theta88 {n : Nat} (hn : 0 < n) :
    LibThetaGenus2.R (gd1 11) (gd2 11) n = 2 * LibEisGen.e LibInt.intR chi88 (LibDivFun.one1 LibInt.intR) n :=
  theta_sum hb1 hb2 (gd1_s 11) (gd2_s 11) chi88_cmult RF1_one RF2_one data88 hn

/-- **The genus difference.** n > 0 ⇒ #{x² + 22y² = n} − #{2x² + 11y² = n} = 2Σ_{d∣n} χ₈(d)χ₋₁₁(n/d). -/
theorem theta88D {n : Nat} (hn : 0 < n) :
    LibThetaGenus2.D (gd1 11) (gd2 11) n = 2 * LibEisGen.e LibInt.intR LibTheta24D.chi8 LibChi11.chi11 n :=
  theta_diff hb1 hb2 (gd1_s 11) (gd2_s 11) LibTheta24D.chi8_cmult LibChi11.chi11_cmult RF1_one RF2_one data88 hn

/-- **x² + 22y².** n > 0 ⇒ 2#{x² + 22y² = n} = 2Σχ₋₈₈(d) + 2Σχ₈(d)χ₋₁₁(n/d). -/
theorem r1_formula88 {n : Nat} (hn : 0 < n) :
    2 * (RF (gd1 11) n : Int) = 2 * LibEisGen.e LibInt.intR chi88 (LibDivFun.one1 LibInt.intR) n
      + 2 * LibEisGen.e LibInt.intR LibTheta24D.chi8 LibChi11.chi11 n :=
  r1_formula hb1 hb2 (gd1_s 11) (gd2_s 11) chi88_cmult LibTheta24D.chi8_cmult LibChi11.chi11_cmult RF1_one RF2_one data88 hn

end LibTheta88

#print axioms LibTheta88.chkG_true
#print axioms LibTheta88.data88
#print axioms LibTheta88.theta88
#print axioms LibTheta88.theta88D
#print axioms LibTheta88.r1_formula88

#print axioms LibTheta88.hb1
#print axioms LibTheta88.hb2
#print axioms LibTheta88.vals
#print axioms LibTheta88.nidv
#print axioms LibTheta88.n2_11
#print axioms LibTheta88.n11_2
#print axioms LibTheta88.RF1_one
#print axioms LibTheta88.RF2_one
