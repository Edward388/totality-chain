/-
  lib/acc/AccSig3LinT.lean — T46 shared library, P vs NP cell 5' (round 1157). **Linear gate count for depth-2 circuits
  over MOD_6 sums with any top function deciding Sigma_3-SAT.** If on words of length N = |tB W (m + 1)| the output is
  any function top of the list of r weighted sums mod 6 (weights arbitrary, top arbitrary: a MOD_6 top gate, a XOR
  top gate or anything else) and it decides Sig3Lang there, then m + 1 < 28 r + 28 (sig3_linT), hence
  N <= (28 r + 28)(137 W + 178) (sig3_linTN). Proof: project by the b2 template (frame bits shift each sum by a
  constant, absorbed into the top function), read the sums off thS (LibAccFE7.nth_thS), apply LibAccFE6.gates_lin.
    mkL, mkL_congr, sig3_linT, sig3_linTN
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3Xor
import lib.acc.AccFE7
import lib.acc.AccSig3NForm
namespace LibAccSig3LinT
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw sw_congr)
open LibAccSubXor (cntB)
open LibAccSubXorTop (b2f)
open LibAccSig3Bin (Sig3Lang encSig3)
open LibAccTop6G (getB)
open LibAccProjG3 (getT getB_fill)
open LibAccB2Proj (encB_fill wfB lang_iff)
open LibAccSig3Mod3 (tB len_fill)
open LibAccBinCnf (fill fillB)
open LibAccSig3NLogN (cb aP sw_proj)
open LibAccSig3Xor (bool_of_iff cntB_cX)
open LibAccFE4 (thS zr)
open LibAccFE7 (nthD nth_thS colL cnt_eq)

/-- The list [f 0, ..., f (r - 1)]. -/
def mkL (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => mkL f r ++ [f r]

theorem mkL_congr (f f' : Nat → Nat) : ∀ r, (∀ g, g < r → f g = f' g) → mkL f r = mkL f' r
  | 0, _ => rfl
  | r + 1, h => by
    show mkL f r ++ [f r] = mkL f' r ++ [f' r]
    rw [mkL_congr f f' r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]

/-- **Linear gate count for any depth-2 circuit over r MOD_6 sums deciding Sigma_3-SAT.** If the output on words of
  length N = |tB W (m + 1)| is any function top of the r weighted sums mod 6 (weights arbitrary; this includes a
  MOD_6 top gate and a XOR top gate) and decides Sig3Lang there, then m + 1 < 28 r + 28. -/
theorem sig3_linT (m W : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a : Nat → Nat → Nat) (r : Nat) (top : List Nat → Bool)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (top (mkL (fun i => md 6 (sw (a i) (getB y) (tB W (m + 1)).length)) r) = true ↔ Sig3Lang y)) :
    m + 1 < 28 * r + 28 := by
  let c : Nat → Nat := fun i => sw (a i) (fun j => cb (getT (tB W (m + 1)) j)) (tB W (m + 1)).length
  let a' : Nat → Nat → Nat := fun g p => aP W (m + 1) (a g) p
  let top' : List Nat → Bool := fun v => top (mkL (fun g => md 6 (c g + nthD v g)) r)
  have gate : ∀ x : Nat → Bool, ∀ g, md 6 (c g + md 6 (sw (a' g) x (m + 1)))
      = md 6 (sw (a g) (getB (fill x (tB W (m + 1)))) (tB W (m + 1)).length) := by
    intro x g
    show md 6 (c g + md 6 (sw (aP W (m + 1) (a g)) x (m + 1))) = _
    rw [LibMod.md_add_r (by decide), ← sw_proj,
      sw_congr (a g) _ (fun j => fillB x (getT (tB W (m + 1)) j)) _ (fun j _ => getB_fill x (tB W (m + 1)) j)]
  refine LibAccFE6.gates_lin (fun i => colL a' i 0 r) r (m + 1) top' (fun x => ?_)
  have e1 : top' (thS (fun i => colL a' i 0 r) (m + 1) x (zr r))
      = top (mkL (fun i => md 6 (sw (a i) (getB (fill x (tB W (m + 1)))) (tB W (m + 1)).length)) r) := by
    show top (mkL (fun g => md 6 (c g + nthD (thS (fun i => colL a' i 0 r) (m + 1) x (zr r)) g)) r) = _
    rw [mkL_congr _ _ r (fun g hg => by rw [nth_thS a' r x g hg (m + 1)])]
    rw [mkL_congr _ _ r (fun g _ => gate x g)]
  rw [e1, cnt_eq, LibAccB2Circ.b2f_bit, cntB_cX]
  have hy := hD (fill x (tB W (m + 1))) (len_fill _ _)
  have he : fill x (tB W (m + 1)) = encSig3 W (LibAccCoEdCnf.unitX x (m + 1) ++ LibAccB2Cnf.ctr (m + 1)) :=
    (encB_fill x (m + 1) W).symm
  rw [he] at hy ⊢
  have hi := lang_iff W _ (wfB x (m + 1) W hW)
  have hs := LibAccB2Sig3.sig3_b2 x (m + 1)
  exact (bool_of_iff _ _ (Iff.trans hy (Iff.trans hi hs))).symm

theorem sig3_linTN (m W : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a : Nat → Nat → Nat) (r : Nat) (top : List Nat → Bool)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (top (mkL (fun i => md 6 (sw (a i) (getB y) (tB W (m + 1)).length)) r) = true ↔ Sig3Lang y)) :
    (tB W (m + 1)).length ≤ (28 * r + 28) * (137 * W + 178) :=
  Nat.le_trans (LibAccSig3NForm.len_le W m) (Nat.mul_le_mul_right _ (Nat.le_of_lt (sig3_linT m W hW a r top hD)))

end LibAccSig3LinT

#print axioms LibAccSig3LinT.mkL
#print axioms LibAccSig3LinT.mkL_congr
#print axioms LibAccSig3LinT.sig3_linT
#print axioms LibAccSig3LinT.sig3_linTN
