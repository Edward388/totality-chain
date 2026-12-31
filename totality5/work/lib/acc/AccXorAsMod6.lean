/-
  lib/acc/AccXorAsMod6.lean — T46 shared library, P vs NP cell 5' (round 841). **A XOR top gate is a MOD_6 top gate with
  outputs 0 or 3.** md 6 (sum of cond (F i y) 3 0 over i < r) = cond (XOR of F i y) 3 0 (md6_x3). So every depth-2
  XOR-of-MOD_6 circuit, with any weights (3 included), is a MOD_6-of-MOD_6 circuit with gate outputs in {0, 3} and top
  test v = 3, and the hashing bounds apply: computing the second count bit needs 2 n J <= 224 W + n when
  224 * 2^J <= n (xor_b2_nlogn, from AccDep2B2.dep2_b2), and deciding Sig3Lang at the template length gives the same
  bound (xor_sig3_nlogn, from AccSig3NLogN.sig3_nlogn). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3NLogN
import lib.acc.AccB2Circ
import lib.acc.AccSig3Xor
namespace LibAccXorAsMod6
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gval)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccMod2Affine (sw)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccSig3Bin (Sig3Lang)
open LibAccTop6G (getB)
open LibAccSig3Mod3 (tB)

theorem md6_x3 (F : Nat → (Nat → Bool) → Bool) (y : Nat → Bool) :
    ∀ r, md 6 (gsum (fun i => cond (F i y) 3 0) r) = cond (xsF F r y) 3 0
  | 0 => rfl
  | r + 1 => by
    show md 6 (gsum (fun i => cond (F i y) 3 0) r + cond (F r y) 3 0) = cond (xor (xsF F r y) (F r y)) 3 0
    rw [← LibMod.md_add_l (by decide), md6_x3 F y r]
    cases xsF F r y <;> cases F r y <;> rfl

theorem beq3 (b : Bool) : Nat.beq (cond b 3 0) 3 = b := by cases b <;> rfl

/-- **XOR-of-MOD_6 circuits (any weights) computing the second count bit: 2 n J <= 224 W + n.** -/
theorem xor_b2_nlogn (m : Nat) (a : Nat → Nat → Nat) (h : Nat → Nat → Bool) (r J : Nat) (hJ : 8 * 28 * 2 ^ J ≤ m + 1)
    (hc : ∀ x : Nat → Bool, xsF (fun i y => h i (md 6 (sw (a i) y (m + 1)))) r x = b2f (cntB x (m + 1))) :
    2 * (m + 1) * J ≤ 8 * 28 * gsum (fun i => cX (Ns a i) (m + 1)) r + (m + 1) :=
  LibAccDep2B2.dep2_b2 m a (fun i v => cond (h i v) 3 0) r (fun v => Nat.beq v 3) J hJ (fun x => by
    show Nat.beq (md 6 (gsum (fun i => cond ((fun i y => h i (md 6 (sw (a i) y (m + 1)))) i x) 3 0) r)) 3 = _
    rw [md6_x3 (fun i y => h i (md 6 (sw (a i) y (m + 1)))) x r, beq3, hc x, LibAccB2Circ.b2f_bit, LibAccSig3Xor.cntB_cX, LibAccSig3NLogN.cX_sw])

/-- **XOR-of-MOD_6 circuits (any weights) deciding Sigma_3-SAT at the template length.** -/
theorem xor_sig3_nlogn (m W J : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a : Nat → Nat → Nat) (h : Nat → Nat → Bool) (r : Nat)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (xsF (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) r (getB y) = true ↔ Sig3Lang y))
    (hJ : 8 * 28 * 2 ^ J ≤ m + 1) :
    2 * (m + 1) * J ≤ 8 * 28 * gsum (fun i => cX (Ns a i) (tB W (m + 1)).length) r + (m + 1) :=
  LibAccSig3NLogN.sig3_nlogn m W J hW a (fun i v => cond (h i v) 3 0) r (fun v => Nat.beq v 3) (fun y hy => by
    show Nat.beq (md 6 (gsum (fun i => cond ((fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) i (getB y)) 3 0) r)) 3
      = true ↔ _
    rw [md6_x3 (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) (getB y) r, beq3]
    exact hD y hy) hJ

end LibAccXorAsMod6

#print axioms LibAccXorAsMod6.md6_x3
#print axioms LibAccXorAsMod6.beq3
#print axioms LibAccXorAsMod6.xor_b2_nlogn
#print axioms LibAccXorAsMod6.xor_sig3_nlogn
