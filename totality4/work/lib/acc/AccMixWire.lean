import lib.acc.AccMixSub
import lib.acc.AccDep2Wire
/-
  lib/acc/AccMixWire.lean — T46 shared library, P vs NP cell 5' (round 386, wall W60: n log n for mixed layers).
  Depth-2 circuits whose layer mixes MOD_6 gates and AND/OR gates of literals, under a MOD_6 top gate with any output
  map: if they compute an RHardB target with constant C on n = m + 1 bits, the wire count W (nonzero weights mod 6
  of MOD_6 gates plus literal positions of AND/OR gates, gsum of cX (supp)) satisfies 2 n J ≤ 8 C W + n whenever
  8 C 2^J ≤ n (mix_nlogn). For MOD_q with 6 ≢ 0 mod q: C = 12 + 2Q (mix_modq), so W = Omega(n log n).
    bad_split, le_mul_pos, no_success_mix, mix_wires, mix_nlogn, mix_modq
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccMixWire
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX inX)
open LibAccHashSum (fact fact_pos)
open LibAccScaleSum (bad Sc all_fail)
open LibAccDep2Wire (scale_ok fin_alg)
open LibAccAOKill (LG)
open LibAccAOCount (isBadAO)
open LibAccRHardB (RHardB rhardB_modq)
open LibAccMixSub (lv supp isBadMD mix_sub)

theorem bad_split (X : Nat → Bool) (n : Nat) (G : Nat → LG) : ∀ r,
    cntS (fun i => isBadMD X n (G i)) r + cntS (fun t => isBadAO X n (G t)) r = gsum (fun i => ind (bad (supp (G i)) X n)) r
  | 0 => rfl
  | r + 1 => by
    show cntS (fun i => isBadMD X n (G i)) r + cond (isBadMD X n (G r)) 1 0
        + (cntS (fun t => isBadAO X n (G t)) r + cond (isBadAO X n (G r)) 1 0)
      = gsum (fun i => ind (bad (supp (G i)) X n)) r + ind (bad (supp (G r)) X n)
    rw [← bad_split X n G r]
    have e : cond (isBadMD X n (G r)) 1 0 + cond (isBadAO X n (G r)) 1 0 = ind (bad (supp (G r)) X n) := by
      cases G r with
      | md a h =>
        show cond (bad (fun j => !(Nat.beq (md 6 (a j)) 0)) X n) 1 0 + cond false 1 0
          = cond (bad (fun j => !(Nat.beq (md 6 (a j)) 0)) X n) 1 0
        rfl
      | ao b lits u v =>
        show cond false 1 0 + cond (bad (fun j => LibAccAOKill.occ lits j) X n) 1 0
          = cond (bad (fun j => LibAccAOKill.occ lits j) X n) 1 0
        exact Nat.zero_add _
    rw [← e]
    generalize cntS (fun i => isBadMD X n (G i)) r = A
    generalize cntS (fun t => isBadAO X n (G t)) r = B
    generalize cond (isBadMD X n (G r)) 1 0 = c
    generalize cond (isBadAO X n (G r)) 1 0 = d
    lib_nat

theorem le_mul_pos (b C : Nat) (Cp : 0 < C) : b ≤ C * b := by
  cases C with
  | zero => exact absurd Cp (Nat.lt_irrefl 0)
  | succ c => rw [Nat.succ_mul]; exact Nat.le_add_left b (c * b)

theorem no_success_mix (n r : Nat) (G : Nat → LG) (T : Nat → Bool) (f : (Nat → Bool) → Bool) (C : Nat) (Cp : 0 < C)
    (hR : RHardB f n C) (hc : ∀ x, T (md 6 (gsum (fun i => lv n (G i) x) r)) = f x) (K α β : Nat) :
    cX (inX (fact n) K α β) n + 1 ≤ C * (Sc (fun i => supp (G i)) r n K α β + 2) := by
  let X := inX (fact n) K α β
  have hs : cntS (fun i => isBadMD X n (G i)) r + cntS (fun t => isBadAO X n (G t)) r = Sc (fun i => supp (G i)) r n K α β :=
    bad_split X n G r
  match Nat.lt_or_ge (cX X n) (C * (cntS (fun i => isBadMD X n (G i)) r + 2) + cntS (fun t => isBadAO X n (G t)) r) with
  | .inl l =>
    refine Nat.le_trans l (Nat.le_trans (Nat.add_le_add_left (le_mul_pos _ C Cp) _) (Nat.le_of_eq ?_))
    rw [← hs]
    generalize cntS (fun i => isBadMD X n (G i)) r = A
    generalize cntS (fun t => isBadAO X n (G t)) r = B
    lib_nat
  | .inr g => exact absurd (mix_sub n r G T f C Cp hR hc X g) (fun z => z)

theorem mix_wires (n r : Nat) (G : Nat → LG) (T : Nat → Bool) (f : (Nat → Bool) → Bool) (C K0 J : Nat) (Cp : 0 < C)
    (hR : RHardB f n C) (hc : ∀ x, T (md 6 (gsum (fun i => lv n (G i) x) r)) = f x)
    (hK : ∀ j, j < J → K0 * 2 ^ j ≤ fact n + 1) :
    n * K0 * J ≤ 4 * C * K0 * gsum (fun i => cX (supp (G i)) n) r + 4 * C * (fact n + 1) :=
  all_fail (fun i => supp (G i)) r n K0 J C hK (fun j _ α β _ _ => no_success_mix n r G T f C Cp hR hc (K0 * 2 ^ j) α β)

/-- **n log n wires for mixed MOD_6 / AND / OR layers.** -/
theorem mix_nlogn (m r : Nat) (G : Nat → LG) (T : Nat → Bool) (f : (Nat → Bool) → Bool) (C J : Nat) (Cp : 0 < C)
    (hR : RHardB f (m + 1) C) (hJ : 8 * C * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => lv (m + 1) (G i) x) r)) = f x) :
    2 * (m + 1) * J ≤ 8 * C * gsum (fun i => cX (supp (G i)) (m + 1)) r + (m + 1) := by
  have main := mix_wires (m + 1) r G T f C (8 * C * (fact m + 1)) J Cp hR hc (scale_ok C m (fact m) J (fact_pos m) hJ)
  have e : fact (m + 1) = fact m * (m + 1) := rfl
  rw [e] at main
  exact fin_alg C m (fact m) _ J Cp main

/-- **MOD_q (6 ≢ 0 mod q) needs Omega(n log n) wires in mixed depth-2 circuits.** -/
theorem mix_modq (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (m r : Nat) (G : Nat → LG) (T : Nat → Bool) (J : Nat)
    (hJ : 8 * (12 + 2 * Q) * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => lv (m + 1) (G i) x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x (m + 1))) 0) :
    2 * (m + 1) * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (supp (G i)) (m + 1)) r + (m + 1) :=
  mix_nlogn m r G T _ (12 + 2 * Q) J (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 12 _))
    (rhardB_modq Q h6 (m + 1)) hJ hc

end LibAccMixWire

#print axioms LibAccMixWire.bad_split
#print axioms LibAccMixWire.le_mul_pos
#print axioms LibAccMixWire.no_success_mix
#print axioms LibAccMixWire.mix_wires
#print axioms LibAccMixWire.mix_nlogn
#print axioms LibAccMixWire.mix_modq
