/-
  lib/acc/AccSig3Lin.lean — T46 shared library, P vs NP cell 5' (round 1156). **Linear gate count for XOR-of-MOD_6
  circuits with any weights deciding Sigma_3-SAT.** An XOR of r gates y -> h_i((sum_j a_ij y_j) mod 6) (weights and
  gate functions arbitrary) on words of length N = |tB W (m + 1)| that decides Sig3Lang there has m + 1 < 28 r + 28
  (sig3_lin), hence N <= (28 r + 28)(137 W + 178) (sig3_linN). Proof: project by the b2 template as in
  LibAccSig3XorQuad (frame bits add a constant per gate, absorbed into the gate function) and apply
  LibAccFE7.circ_lin. This contains LibAccSig3Gates (MOD_3 gates, 0/1 weights) up to the constant.
    sig3_lin, sig3_linN
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3Xor
import lib.acc.AccFE7
import lib.acc.AccSig3NForm
namespace LibAccSig3Lin
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw sw_congr)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccGateMerge (xsF_congr)
open LibAccSig3Bin (Sig3Lang encSig3)
open LibAccTop6G (getB)
open LibAccProjG3 (getT getB_fill)
open LibAccB2Proj (encB_fill wfB lang_iff)
open LibAccSig3Mod3 (tB len_fill)
open LibAccBinCnf (fill fillB)
open LibAccSig3NLogN (cb aP sw_proj)
open LibAccSig3Xor (xsF_comp bool_of_iff cntB_cX)

/-- **Linear gate count for XOR-of-MOD_6 circuits (any weights) deciding Sigma_3-SAT.** An XOR of r MOD_6 gates
  y -> h_i((sum_j a_ij y_j) mod 6) on words of length N = |tB W (m + 1)| that decides Sig3Lang there has
  m + 1 < 28 r + 28. -/
theorem sig3_lin (m W : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a : Nat → Nat → Nat) (h : Nat → Nat → Bool) (r : Nat)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (xsF (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) r (getB y) = true ↔ Sig3Lang y)) :
    m + 1 < 28 * r + 28 := by
  let c : Nat → Nat := fun i => sw (a i) (fun j => cb (getT (tB W (m + 1)) j)) (tB W (m + 1)).length
  let a' : Nat → Nat → Nat := fun g p => aP W (m + 1) (a g) p
  let h' : Nat → Nat → Bool := fun g v => h g (md 6 (c g + v))
  have gate : ∀ x : Nat → Bool, ∀ g, h' g (md 6 (sw (a' g) x (m + 1)))
      = h g (md 6 (sw (a g) (getB (fill x (tB W (m + 1)))) (tB W (m + 1)).length)) := by
    intro x g
    show h g (md 6 (c g + md 6 (sw (aP W (m + 1) (a g)) x (m + 1)))) = _
    rw [LibMod.md_add_r (by decide), ← sw_proj,
      sw_congr (a g) _ (fun j => fillB x (getT (tB W (m + 1)) j)) _ (fun j _ => getB_fill x (tB W (m + 1)) j)]
  have hC : ∀ x : Nat → Bool, xsF (fun g y => h' g (md 6 (sw (a' g) y (m + 1)))) r x = b2f (cntB x (m + 1)) := by
    intro x
    rw [xsF_congr _ (fun i y => (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) i
        (getB (fill y (tB W (m + 1))))) x r (fun i _ => gate x i),
      xsF_comp (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) (fun y => getB (fill y (tB W (m + 1)))) x r,
      LibAccB2Circ.b2f_bit, cntB_cX]
    have hy := hD (fill x (tB W (m + 1))) (len_fill _ _)
    have he : fill x (tB W (m + 1)) = encSig3 W (LibAccCoEdCnf.unitX x (m + 1) ++ LibAccB2Cnf.ctr (m + 1)) :=
      (encB_fill x (m + 1) W).symm
    rw [he] at hy ⊢
    have hi := lang_iff W _ (wfB x (m + 1) W hW)
    have hs := LibAccB2Sig3.sig3_b2 x (m + 1)
    exact bool_of_iff _ _ (Iff.trans hy (Iff.trans hi hs))
  exact LibAccFE7.circ_lin (m + 1) r h' a' hC

/-- **In the input length:** N = |tB W (m + 1)| < (28 r + 28)(137 W + 178), so the number of gates is of order at
  least N / W, W about log2 of the instance size. -/
theorem sig3_linN (m W : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a : Nat → Nat → Nat) (h : Nat → Nat → Bool) (r : Nat)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (xsF (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) r (getB y) = true ↔ Sig3Lang y)) :
    (tB W (m + 1)).length ≤ (28 * r + 28) * (137 * W + 178) :=
  Nat.le_trans (LibAccSig3NForm.len_le W m) (Nat.mul_le_mul_right _ (Nat.le_of_lt (sig3_lin m W hW a h r hD)))

end LibAccSig3Lin

#print axioms LibAccSig3Lin.sig3_lin
#print axioms LibAccSig3Lin.sig3_linN
