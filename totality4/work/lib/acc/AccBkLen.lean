/-
  lib/acc/AccBkLen.lean — T46 shared library, P vs NP cell 5' (round 976, W66deg D6). **Length of the bit-k
  template.** The Sigma_3-SAT instance carrying bit k of the count of n bits, at code width W, has length
  |tBk k W n| = n (4 + 2W) + (k + 2)(4 + 2W) + n (k + 1) 16 (10 + 8W) + W + 2 (len_tBk; per bit and input two g3
  gadgets, sum_lay, sum_stepsK, sum_initK). So sig3_xor_bk is stated at input length N = Theta(n k W).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3XorBk
import lib.acc.AccTBLen
namespace LibAccBkLen
set_option autoImplicit false
open LibAccBinCnf (lenCl sumL len_tmpl tCnfB cst len_cst cLit)
open LibAccSig3Bin (hdr)
open LibAccB2Cnf (g3)
open LibAccMcsp (mapB)
open LibAccProjG3 (len_app)
open LibAccTBLen (len_hdr sumL_app sum_units sum_g3 map_app')
open LibAccCtrK (bt cv fa2 fd2 lay stepsK initK)
open LibAccBkProj (tmplBk)

theorem sum_lay (W p : Nat) : ∀ k, sumL (lenCl W) (mapB (mapB cLit) (lay k p)) = k * (16 * (10 + 8 * W))
  | 0 => (Nat.zero_mul _).symm
  | k + 1 => by
    show sumL (lenCl W) (mapB (mapB cLit) (lay k p ++ (g3 fa2 (bt k p) (bt k p) (cv k p) (bt k (p + 1))
      ++ g3 fd2 (bt k p) (bt k p) (cv k p) (cv (k + 1) p)))) = (k + 1) * (16 * (10 + 8 * W))
    rw [map_app', map_app', sumL_app, sumL_app, sum_lay W p k, sum_g3, sum_g3,
      show (k + 1) * (16 * (10 + 8 * W)) = k * (16 * (10 + 8 * W)) + 16 * (10 + 8 * W) from Nat.succ_mul k _]
    generalize k * (16 * (10 + 8 * W)) = a; generalize W = b; lib_nat

theorem sum_stepsK (W k : Nat) : ∀ n, sumL (lenCl W) (mapB (mapB cLit) (stepsK k n)) = n * (k * (16 * (10 + 8 * W)))
  | 0 => (Nat.zero_mul _).symm
  | n + 1 => by
    show sumL (lenCl W) (mapB (mapB cLit) (stepsK k n ++ lay k n)) = (n + 1) * (k * (16 * (10 + 8 * W)))
    rw [map_app', sumL_app, sum_stepsK W k n, sum_lay,
      show (n + 1) * (k * (16 * (10 + 8 * W))) = n * (k * (16 * (10 + 8 * W))) + k * (16 * (10 + 8 * W)) from Nat.succ_mul n _]

theorem sum_initK (W : Nat) : ∀ k, sumL (lenCl W) (mapB (mapB cLit) (initK k)) = k * (4 + 2 * W)
  | 0 => (Nat.zero_mul _).symm
  | k + 1 => by
    show sumL (lenCl W) (mapB (mapB cLit) (initK k ++ [[(false, bt k 0)]])) = (k + 1) * (4 + 2 * W)
    rw [map_app', sumL_app, sum_initK W k, show (k + 1) * (4 + 2 * W) = k * (4 + 2 * W) + (4 + 2 * W) from Nat.succ_mul k _]
    show k * (4 + 2 * W) + (2 + 1 * (2 + 2 * W) + 0) = k * (4 + 2 * W) + (4 + 2 * W)
    generalize k * (4 + 2 * W) = a; generalize W = b; lib_nat

/-- **Length of the bit-k template.** -/
theorem len_tBk (k W n : Nat) : (LibAccSig3XorBk.tBk k W n).length
    = n * (4 + 2 * W) + (k + 2) * (4 + 2 * W) + n * ((k + 1) * (16 * (10 + 8 * W))) + W + 2 := by
  show (cst (hdr W) ++ tCnfB W (tmplBk k n)).length = _
  rw [len_app, len_cst, len_hdr, len_tmpl, tmplBk, sumL_app, sum_units]
  show W + 1 + (1 + (n * (4 + 2 * W) + sumL (lenCl W) (mapB (mapB cLit) (initK (k + 1) ++ (stepsK (k + 1) n ++ [[(true, bt k n)]]))))) = _
  rw [map_app', map_app', sumL_app, sumL_app, sum_initK, sum_stepsK]
  show W + 1 + (1 + (n * (4 + 2 * W) + ((k + 1) * (4 + 2 * W) + (n * ((k + 1) * (16 * (10 + 8 * W))) + (2 + 1 * (2 + 2 * W) + 0))))) = _
  rw [show (k + 2) * (4 + 2 * W) = (k + 1) * (4 + 2 * W) + (4 + 2 * W) from Nat.succ_mul (k + 1) _]
  generalize n * (4 + 2 * W) = a; generalize (k + 1) * (4 + 2 * W) = c; generalize n * ((k + 1) * (16 * (10 + 8 * W))) = d
  generalize W = b; lib_nat

end LibAccBkLen

#print axioms LibAccBkLen.sum_lay
#print axioms LibAccBkLen.sum_stepsK
#print axioms LibAccBkLen.sum_initK
#print axioms LibAccBkLen.len_tBk
