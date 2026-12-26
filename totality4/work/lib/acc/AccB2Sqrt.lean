/-
  lib/acc/AccB2Sqrt.lean — T46 shared library, P vs NP cell 5' (round 1276, ladder J7 to cell A).
  dep2_sqrt: a depth-2 MOD_6 circuit (arbitrary weights and gate functions) computing bit 1 of the count on m + 1
  inputs has r gates with m + 1 < (r+2)(2r+3) (from AccJzsAny.bottom_sqrt). sig3_sqrt: the same bound for circuits
  deciding Sigma_3-SAT on instances of length |tB W (m+1)| <= (m+1)(137 W + 178), through the projection of
  AccSig3NLogN. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccJzsAny
import lib.acc.AccSig3NLogN
namespace LibAccB2Sqrt
open LibMod (md)
open LibAccCoverB (sumN)
open LibAccMod2Affine (sw sw_congr)
open LibAccDep2Sep (gsum gsum_congr gval)
open LibAccB2Forms (bit1)
open LibAccJzsGates (b2)
open LibAccSig3Bin (Sig3Lang encSig3)
open LibAccTop6G (getB)
open LibAccB2Proj (encB_fill wfB lang_iff)
open LibAccSig3Mod3 (tB len_fill)
open LibAccBinCnf (fill)
open LibAccSig3NLogN (aP hP gval_proj cX_sw)

theorem bit1_b2 : ∀ c, bit1 c = b2 c
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | c + 4 => by
    show bit1 c = Nat.ble 2 (md 4 (c + 4 * 1))
    rw [LibMod.md_add_mul LibAccJzsGates.four_pos]; exact bit1_b2 c

theorem gsum_sumN (f : Nat → Nat) : ∀ r, gsum f r = sumN f r
  | 0 => rfl
  | r + 1 => by show gsum f r + f r = sumN f r + f r; rw [gsum_sumN f r]

def toB (x : Nat → Nat) (i : Nat) : Bool := !Nat.beq (x i) 0

theorem sw_sum (a x : Nat → Nat) (hx : ∀ i, x i ≤ 1) : ∀ n, sw a (toB x) n = sumN (fun i => a i * x i) n
  | 0 => rfl
  | n + 1 => by
    show sw a (toB x) n + cond (toB x n) (a n) 0 = sumN (fun i => a i * x i) n + a n * x n
    rw [sw_sum a x hx n]
    have h := hx n
    unfold toB
    generalize x n = v at h
    match v, h with
    | 0, _ => rfl
    | 1, _ => show _ + a n = _ + a n * 1; rw [Nat.mul_one]
    | k + 2, h => exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero k)

/-- **dep2_sqrt.** A depth-2 MOD_6 circuit (gates h i of the weighted sums a i, top T) computing bit 1 of the count
    on m + 1 inputs has r gates with m + 1 < (r+2)(2r+3). -/
theorem dep2_sqrt (m : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool)
    (hc : ∀ x, T (md 6 (gsum (gval (m + 1) a h x) r)) = bit1 (sw (fun _ => 1) x (m + 1))) :
    m + 1 < (r + 2) * (2 * r + 3) := by
  cases Nat.lt_or_ge (m + 1) ((r + 2) * (2 * r + 3)) with
  | inl l => exact l
  | inr g =>
    exact (LibAccJzsAny.bottom_sqrt (m + 1) r a (fun ρ => T (md 6 (sumN (fun i => h i (ρ i)) r)))
      (fun ρ ρ' e => by rw [LibAccTernPar.sum_congr _ _ r (fun i hi => by rw [e i hi])])
      (fun x hx => by
        have := hc (toB x)
        rw [gsum_sumN, sw_sum _ x hx, bit1_b2] at this
        rw [show sumN x (m + 1) = sumN (fun i => 1 * x i) (m + 1) from
          LibAccTernPar.sum_congr _ _ _ (fun i _ => (Nat.one_mul _).symm)]
        refine Eq.trans ?_ this
        show T (md 6 (sumN (fun i => h i (md 6 (sumN (fun i' => a i i' * x i') (m + 1)))) r)) =
          T (md 6 (sumN (fun i => h i (md 6 (sw (a i) (toB x) (m + 1)))) r))
        rw [LibAccTernPar.sum_congr (fun i => h i (md 6 (sw (a i) (toB x) (m + 1))))
          (fun i => h i (md 6 (sumN (fun i' => a i i' * x i') (m + 1)))) r (fun i _ => by rw [sw_sum (a i) x hx])])
      g).elim

/-- **sig3_sqrt.** A depth-2 MOD_6 circuit with r gates deciding Sigma_3-SAT on the instances of length
    |tB W (m+1)| (about (m+1) log(m+1)) has m + 1 < (r+2)(2r+3). -/
theorem sig3_sqrt (m W : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (T (md 6 (gsum (gval (tB W (m + 1)).length a h (getB y)) r)) = true ↔ Sig3Lang y)) :
    m + 1 < (r + 2) * (2 * r + 3) :=
  dep2_sqrt m (fun i => aP W (m + 1) (a i)) (hP W (m + 1) a h) r T (fun x => by
    rw [← gsum_congr _ _ r (fun i _ => gval_proj W (m + 1) a h x i)]
    have hy := hD (fill x (tB W (m + 1))) (len_fill _ _)
    have he : fill x (tB W (m + 1)) = encSig3 W (LibAccCoEdCnf.unitX x (m + 1) ++ LibAccB2Cnf.ctr (m + 1)) :=
      (encB_fill x (m + 1) W).symm
    rw [he] at hy
    have hi := lang_iff W _ (wfB x (m + 1) W hW)
    have hs := LibAccB2Sig3.sig3_b2 x (m + 1)
    rw [he, ← cX_sw]
    cases e : bit1 (LibAccB2Cnf.cX x (m + 1)) with
    | true => exact hy.2 (hi.2 (hs.2 e))
    | false =>
      cases hv : T (md 6 (gsum (gval (tB W (m + 1)).length a h
          (getB (encSig3 W (LibAccCoEdCnf.unitX x (m + 1) ++ LibAccB2Cnf.ctr (m + 1))))) r)) with
      | false => rfl
      | true => rw [← e]; exact (hs.1 (hi.1 (hy.1 hv))).symm)

end LibAccB2Sqrt

#print axioms LibAccB2Sqrt.bit1_b2
#print axioms LibAccB2Sqrt.gsum_sumN
#print axioms LibAccB2Sqrt.sw_sum
#print axioms LibAccB2Sqrt.dep2_sqrt
#print axioms LibAccB2Sqrt.sig3_sqrt
