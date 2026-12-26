/-
  lib/acc/AccSig3XorW.lean — T46 shared library, P vs NP cell 5' (round 763). **One weight per gate.** The quadratic
  bound of AccSig3Xor for XOR-of-MOD_6 circuits deciding Sig3Lang holds when every bottom gate uses one weight value:
  a_ij in {0, w_i} with w_i < 6 (sig3_xorW). Such a gate reads w_i * (count on its set), a function of the count mod 6,
  so it is again a counting gate with a new 6-bit code (e6, md_mul_r). Mixed weights inside one gate remain open
  (round 762: the window lemma fails for them).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3Xor
namespace LibAccSig3XorW
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX gsum_le)
open LibAccDep2Wire (Ns)
open LibAccMod2Affine (sw sw_congr)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccMod3Gates (sz sz_gsum)
open LibAccSubPeriod (Fm)
open LibAccGateMerge (gF xsF_congr)
open LibAccSig3Bin (Sig3Lang encSig3)
open LibAccTop6G (getB)
open LibAccProjG3 (getT getB_fill)
open LibAccB2Proj (encB_fill wfB lang_iff)
open LibAccSig3Mod3 (tB len_fill)
open LibAccBinCnf (fill fillB)
open LibAccCntInj (cX_inj)
open LibAccSig3NLogN (findP pos_tB cb aP sw_proj)
open LibAccGateWin (ind_mono)
open LibAccWires2 (wires2)
open LibAccSig3Xor (e6 e6_lt Fm_e6 cntB_cX xsF_comp bool_of_iff)

theorem sw_w (a : Nat → Nat) (w : Nat) (ha : ∀ j, a j = 0 ∨ a j = w) (x : Nat → Bool) :
    ∀ n, sw a x n = w * cntS (fun j => !Nat.beq (a j) 0) x n
  | 0 => by show 0 = w * 0; rw [Nat.mul_zero]
  | n + 1 => by
    show sw a x n + cond (x n) (a n) 0 = w * (cntS (fun j => !Nat.beq (a j) 0) x n + cond ((!Nat.beq (a n) 0) && x n) 1 0)
    rw [sw_w a w ha x n]
    generalize cntS (fun j => !Nat.beq (a j) 0) x n = C
    cases ha n with
    | inl e =>
      rw [e]
      have z : cond (x n) 0 0 = 0 := by cases x n <;> rfl
      rw [z]
      show w * C + 0 = w * (C + 0)
      rfl
    | inr e =>
      rw [e]
      cases w with
      | zero => cases x n <;> (show 0 * C + _ = 0 * (C + _); rw [Nat.zero_mul, Nat.zero_mul]; rfl)
      | succ w' =>
        cases x n
        · show (w' + 1) * C + 0 = (w' + 1) * (C + 0); rfl
        · show (w' + 1) * C + (w' + 1) = (w' + 1) * (C + 1)
          generalize w' + 1 = v; lib_nat

theorem md_cw (c w v : Nat) : md 6 (c + w * md 6 v) = md 6 (c + w * v) := by
  rw [← LibMod.md_add_r (by decide) c (w * md 6 v), LibMod.md_mul_r (by decide), LibMod.md_add_r (by decide)]

/-- **One weight per gate.** -/
theorem sig3_xorW (m W : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a : Nat → Nat → Nat) (w : Nat → Nat)
    (ha : ∀ i j, a i j = 0 ∨ a i j = w i) (hw : ∀ i, w i < 6)
    (h : Nat → Nat → Bool) (r : Nat)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (xsF (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) r (getB y) = true ↔ Sig3Lang y)) :
    (m + 1) * (m + 1) ≤ (m + 1) + 22 * gsum (fun i => cX (Ns a i) (tB W (m + 1)).length) r := by
  let c : Nat → Nat := fun i => sw (a i) (fun j => cb (getT (tB W (m + 1)) j)) (tB W (m + 1)).length
  let S' : Nat → Nat → Bool := fun i p => !Nat.beq (aP W (m + 1) (a i) p) 0
  let fm' : Nat → Nat := fun i => e6 (fun v => h i (md 6 (c i + w i * v)))
  have gate : ∀ x : Nat → Bool, ∀ i, gF (m + 1) S' fm' i x
      = h i (md 6 (sw (a i) (getB (fill x (tB W (m + 1)))) (tB W (m + 1)).length)) := by
    intro x i
    show Fm (fm' i) (cntS (S' i) x (m + 1)) = _
    rw [Fm_e6, md_cw, ← sw_w (aP W (m + 1) (a i)) (w i) (fun p => ha i _) x (m + 1), ← sw_proj,
      sw_congr (a i) _ (fun j => fillB x (getT (tB W (m + 1)) j)) _ (fun j _ => getB_fill x (tB W (m + 1)) j)]
  have hC : ∀ x : Nat → Bool, xsF (gF (m + 1) S' fm') r x = b2f (cntB x (m + 1)) := by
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
  have w2 := wires2 (m + 1) r S' fm' (fun g _ => e6_lt _) hC
  refine Nat.le_trans w2 (Nat.add_le_add_left (Nat.mul_le_mul_left 22 (gsum_le _ _ r (fun i _ => ?_))) _)
  rw [← sz_gsum]
  refine Nat.le_trans (gsum_le _ (fun p => ind (Ns a i (findP p (tB W (m + 1))))) (m + 1) (fun p _ => ind_mono _ _ (fun e => ?_)))
    (cX_inj (fun p => findP p (tB W (m + 1))) _ (m + 1) (Ns a i) (fun p hp => (pos_tB W (m + 1) p hp).2)
      (fun p q hp hq e => by
        have h1 := (pos_tB W (m + 1) p hp).1
        have h2 := (pos_tB W (m + 1) q hq).1
        rw [e] at h1; rw [h1] at h2; exact Sum.inr.inj h2))
  show (!(Nat.beq (md 6 (a i (findP p (tB W (m + 1))))) 0)) = true
  have e' : (!Nat.beq (a i (findP p (tB W (m + 1)))) 0) = true := e
  cases ha i (findP p (tB W (m + 1))) with
  | inl z => rw [z] at e'; exact absurd e' (fun q => Bool.noConfusion q)
  | inr z => rw [z] at e' ⊢; rw [LibMod.md_of_lt (by decide) (hw i)]; exact e'

end LibAccSig3XorW

#print axioms LibAccSig3XorW.sw_w
#print axioms LibAccSig3XorW.md_cw
#print axioms LibAccSig3XorW.sig3_xorW
