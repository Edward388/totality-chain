/-
  lib/Theta35.lean — T46 shared library (G1563c): the genus theta series of discriminant −35 (class number 2),
  the q = 3 instance of the PairSym family f₁ = x² + xy + q²y², f₂ = qx² + xy + qy²:

      r₁(n) + r₂(n) = 2 Σ_{d ∣ n} χ₋₃₅(d),   r₁(n) − r₂(n) = 2 Σ_{d ∣ n} χ₋₇(d) χ₅(n/d),
      r₁ = #{x² + xy + 9y² = n},  r₂ = #{3x² + xy + 3y² = n},  n > 0.

    data35         the LocalData at every prime (split: PairSymA / PairSymB, split prime 3: PairSymQ,
                   inert: Root35, ramified 5 = 2q − 1 and 7 = 2q + 1: RamSym)
    theta35        r₁ + r₂ = 2E(χ₋₃₅, 1)
    theta35D       r₁ − r₂ = 2E(χ₋₇, χ₅)
    r1_formula35   2r₁ = 2E(χ₋₃₅, 1) + 2E(χ₋₇, χ₅)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ThetaGenus2
import lib.Root35
import lib.PairSymQ
import lib.Theta15

namespace LibTheta35
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibChi11 LibFormCount LibFormRel LibPairSymA LibPairSymB LibPairSymQ
  LibRamSym LibSplit35 LibComp35 LibRoot35 LibThetaGenus2

/-- residue table mod 35: inert residues have ψ₁ + ψ₂ = 0, and χ₋₃₅ ∈ {1, −1} or the residue is divisible by 5 or 7 -/
def chkG : Bool := allB 35 (fun r =>
  (!(ieq (F35 r) (-1)) || ieq (LibSplit7.F7 (md 7 r) + LibTheta20D.F5 (md 5 r)) 0) &&
  (ieq (F35 r) 1 || ieq (F35 r) (-1) || (ieq (F35 r) 0 && (Nat.beq (md 5 r) 0 || Nat.beq (md 7 r) 0))))

set_option maxRecDepth 100000 in
theorem chkG_true : chkG = true := by decide

theorem vals (p : Nat) : LibSplit7.chi7 p = LibSplit7.F7 (md 7 (md 35 p)) ∧ LibTheta20D.chi5 p = LibTheta20D.F5 (md 5 (md 35 p)) := by
  unfold LibSplit7.chi7 LibTheta20D.chi5
  rw [md7_of_md35, md5_of_md35]; exact ⟨rfl, rfl⟩

theorem dec3 (p : Nat) : 3 ∣ p ∨ ¬ 3 ∣ p := by
  cases e : Nat.beq (md 3 p) 0
  · exact Or.inr (fun hd => by rw [md_zero_of_dvd (by decide) hd] at e; exact Bool.noConfusion e)
  · exact Or.inl (dvd_of_md_zero (Nat.eq_of_beq_eq_true e))

theorem nidv {p q : Nat} (hP : LibPrimePow.Prime p) (hQ : LibPrimePow.Prime q) (hq : ¬ q ∣ p) :
    ¬ IDv (p : Int) ((q : Nat) : Int) := fun h => LibTheta15.ndvd_small hP hQ hq (idv_natAbs h)

theorem f1q_bound2 : ∀ (m : Nat) (x y : Int), f1q (Qc 2) x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m := f1q_bound 2
theorem f2q_bound2 : ∀ (m : Nat) (x y : Int), f2q (Qc 2) x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m := f2q_bound 2
theorem f1q_s2 : ∀ k a b : Int, f1q (Qc 2) (k * a) (k * b) = k * k * f1q (Qc 2) a b := f1q_s (Qc 2)
theorem f2q_s2 : ∀ k a b : Int, f2q (Qc 2) (k * a) (k * b) = k * k * f2q (Qc 2) a b := f2q_s (Qc 2)

/-- **Local data at every prime** for (x² + xy + 9y², 3x² + xy + 3y²). -/
theorem data35 (p : Nat) (hP : LibPrimePow.Prime p) :
    LocalData (f1q (Qc 2)) (f2q (Qc 2)) chi35 LibSplit7.chi7 LibTheta20D.chi5 p := by
  obtain ⟨tA, tB⟩ := LibTwoSqPiQ.and_split (allB_spec _ _ chkG_true (md 35 p) (md_lt (by decide) p))
  obtain ⟨v7, v5⟩ := vals p
  rcases LibTheta11.or3 tB with h1 | hm1 | h0
  · have hc : chi35 p = 1 := eq_of_ieq h1
    have h57 := prime_to_35 (n := p) (by rw [hc]; decide)
    cases dec3 p with
    | inl hd =>
      have e := LibTheta15.prime_eq hP P3 hd
      subst e
      exact LocalData.split12 ⟨pairQ12 (qN := 2) P3⟩ ⟨pairQ21 (qN := 2) P3⟩ hc (by decide) (by decide)
    | inr h3 =>
      have hq : ¬ IDv (p : Int) (Qc 2) := nidv hP P3 h3
      have hm : ¬ IDv (p : Int) (2 * Qc 2 - 1) := nidv hP P5 h57.1
      have hpl : ¬ IDv (p : Int) (2 * Qc 2 + 1) := nidv hP P7 h57.2
      obtain ⟨u, v, h | h⟩ := split35 hP hc
      · obtain ⟨e7, e5⟩ := gen1 h h57.1 h57.2
        exact LocalData.split11 ⟨pairA11 h hP.1 hP.2 hm hpl⟩ ⟨pairA22 h hP.1 hP.2 hq hm hpl⟩ hc
          (by rw [e7, e5]; decide) (by rw [e7, e5]; decide)
      · obtain ⟨e7, e5⟩ := gen2 h h57.1 h57.2
        exact LocalData.split12 ⟨pairB12 h hP.1 hP.2 hq hm hpl⟩ ⟨pairB21 h hP.1 hP.2 hq hm hpl⟩ hc
          (by rw [e7, e5]; decide) (by rw [e7, e5]; decide)
  · have hc : chi35 p = -1 := eq_of_ieq hm1
    have hs := eq_of_ieq (LibTheta40.imp tA hm1)
    have hprod : LibSplit7.chi7 p * LibTheta20D.chi5 p = -1 := by rw [← chi35_eq]; exact hc
    exact LocalData.inert (inert35_f1 hP hc) (inert35_f2 hP hc) hc hprod (by rw [v7, v5]; exact hs)
  · obtain ⟨_, hd⟩ := LibTwoSqPiQ.and_split h0
    rcases LibGenus20.or2' hd with e | e
    · have e5 := LibTheta15.prime_eq hP P5 (dvd_of_md_zero (by rw [md5_of_md35]; exact Nat.eq_of_beq_eq_true e))
      subst e5
      exact LocalData.ramSwap (fun n => ram_m (qN := 2) (L := 5) rfl P5 n) (by decide) (by decide) (by decide)
    · have e7 := LibTheta15.prime_eq hP P7 (dvd_of_md_zero (by rw [md7_of_md35]; exact Nat.eq_of_beq_eq_true e))
      subst e7
      exact LocalData.ramSwap (fun n => ram_p (qN := 2) (L := 7) rfl P7 n) (by decide) (by decide) (by decide)

theorem RF1_one : RF (f1q (Qc 2)) 1 = 2 := by decide
theorem RF2_one : RF (f2q (Qc 2)) 1 = 0 := by decide

/-- **Genus theta series of discriminant −35.** n > 0 ⇒ #{x² + xy + 9y² = n} + #{3x² + xy + 3y² = n} = 2Σ_{d∣n} χ₋₃₅(d). -/
theorem theta35 {n : Nat} (hn : 0 < n) :
    LibThetaGenus2.R (f1q (Qc 2)) (f2q (Qc 2)) n = 2 * LibEisGen.e LibInt.intR chi35 (LibDivFun.one1 LibInt.intR) n :=
  theta_sum f1q_bound2 f2q_bound2 f1q_s2 f2q_s2 chi35_cmult RF1_one RF2_one data35 hn

/-- **The genus difference.** n > 0 ⇒ #{x² + xy + 9y² = n} − #{3x² + xy + 3y² = n} = 2Σ_{d∣n} χ₋₇(d)χ₅(n/d). -/
theorem theta35D {n : Nat} (hn : 0 < n) :
    LibThetaGenus2.D (f1q (Qc 2)) (f2q (Qc 2)) n = 2 * LibEisGen.e LibInt.intR LibSplit7.chi7 LibTheta20D.chi5 n :=
  theta_diff f1q_bound2 f2q_bound2 f1q_s2 f2q_s2 LibSplit7.chi7_cmult LibTheta20D.chi5_cmult RF1_one RF2_one data35 hn

/-- **x² + xy + 9y².** n > 0 ⇒ 2#{x² + xy + 9y² = n} = 2Σχ₋₃₅(d) + 2Σχ₋₇(d)χ₅(n/d). -/
theorem r1_formula35 {n : Nat} (hn : 0 < n) :
    2 * (RF (f1q (Qc 2)) n : Int) = 2 * LibEisGen.e LibInt.intR chi35 (LibDivFun.one1 LibInt.intR) n
      + 2 * LibEisGen.e LibInt.intR LibSplit7.chi7 LibTheta20D.chi5 n :=
  r1_formula f1q_bound2 f2q_bound2 f1q_s2 f2q_s2 chi35_cmult LibSplit7.chi7_cmult LibTheta20D.chi5_cmult RF1_one RF2_one data35 hn

end LibTheta35

#print axioms LibTheta35.chkG_true
#print axioms LibTheta35.data35
#print axioms LibTheta35.theta35
#print axioms LibTheta35.theta35D
#print axioms LibTheta35.r1_formula35

#print axioms LibTheta35.vals
#print axioms LibTheta35.dec3
#print axioms LibTheta35.nidv
#print axioms LibTheta35.f1q_bound2
#print axioms LibTheta35.f2q_bound2
#print axioms LibTheta35.f1q_s2
#print axioms LibTheta35.f2q_s2
#print axioms LibTheta35.RF1_one
#print axioms LibTheta35.RF2_one
