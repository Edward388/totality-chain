/-
  lib/acc/AccSeedSym.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the
  Beigel–Tarui value theorem (AccSeedConv.bt_value) read as a SYM gate over AND terms. The nested residues depend only
  on the value modulo the innermost modulus Mb, so the folded polynomial can be given natural coefficients below Mb
  (AccNatCoef.natP) and expanded into AND terms (AccConvExpand.expand); the circuit value is then a fixed function of
  the number of true AND terms.
    bmod_emd, nest_emd     nest (M :: Ms) y depends only on y mod lastD M Ms
    allPos_foldAu          every modulus of the self-tuning fold is at least 2
    bt_sym                 circuit value = hR (number of true terms in expand (natP Mb Q)), for any first layer
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedConv

namespace LibAccSeedSym
open LibMod LibAccEvalI LibAccBMod LibAccDepthSeed LibAccFoldA LibAccWirePol LibAccSeedTop LibAccListed
  LibAccGoodMajor LibAccTopMaj LibAccTopMajC LibAccLayerC LibAccFoldGen LibAccFoldAuto LibAccSeedPar
  LibAccSeedPar2 LibAccSeedConv LibAccAmpDepth LibAccNatCoef LibAccConvExpand LibAccSubstI LibAccFoldStep

theorem bmod_emd {m : Nat} (hm : 0 < m) (y : Int) : bmod m (Int.ofNat (emd m y)) = bmod m y := by
  have e : emd m (Int.ofNat (emd m y)) = emd m y := md_of_lt hm (emd_lt hm y)
  unfold bmod; rw [e]

def lastD : Nat → List Nat → Nat
  | M, [] => M
  | _, M' :: Ms => lastD M' Ms

theorem nest_emd (y : Int) : ∀ (Ms : List Nat) (M : Nat), 0 < lastD M Ms →
    nest (M :: Ms) y = nest (M :: Ms) (Int.ofNat (emd (lastD M Ms) y))
  | [], M, h => (bmod_emd h y).symm
  | M' :: Ms, M, h => by
    show bmod M (nest (M' :: Ms) y) = bmod M (nest (M' :: Ms) (Int.ofNat (emd (lastD M' Ms) y)))
    rw [← nest_emd y Ms M' h]

def AllPos : List Nat → Prop
  | [] => True
  | M :: Ms => 1 ≤ M ∧ AllPos Ms

theorem lastD_pos : ∀ (Ms : List Nat) (M : Nat), AllPos (M :: Ms) → 0 < lastD M Ms
  | [], _, h => h.1
  | M' :: Ms, _, h => lastD_pos Ms M' h.2

theorem allPos_foldAu : ∀ (Ls : List LayG) (r : PolI), AllM2 Ls → AllPos (foldAu Ls r).2
  | [], _, _ => trivial
  | (_, _, _, _) :: Ls, _, ⟨hm, hA⟩ =>
    ⟨Nat.le_trans (Nat.le_succ 1) (two_le_sqNat hm _), allPos_foldAu Ls _ hA⟩

theorem evalI_vB (Q : PolI) (v : List Bool) : evalI Q (ptL v) = evalI Q (LibAccNatCoef.vB (nthB v)) :=
  evalI_congr (fun i => by
    show Int.ofNat (LibAccMultilin.bv (nthB v i)) = Int.ofNat (cond (nthB v i) 1 0)
    cases nthB v i <;> rfl) Q

/-- the folded polynomial in the input variables. -/
def polQ (v : List Bool) (Gl : GL) (out : Nat) : PolI :=
  renI (fun i => (dec i).2) (foldAu (parL2 (shG Gl) (fS v Gl)) (topR2 out (nS v Gl))).1

def modsQ (v : List Bool) (Gl : GL) (out : Nat) : List Nat := (foldAu (parL2 (shG Gl) (fS v Gl)) (topR2 out (nS v Gl))).2

/-- **The circuit value is a function of the number of true AND terms.** -/
theorem bt_sym (v : List Bool) (gs : List LG) (k a b : Nat) (Gl : GL) (hS : StatOK ((gs, k, a, b) :: Gl)) (out : Nat)
    (hbad : 2 * cntP (lbs v ((gs, k, a, b) :: Gl)) (badS (lbs v ((gs, k, a, b) :: Gl))) < totP (lbs v ((gs, k, a, b) :: Gl))) :
    ∃ M Ms, modsQ v ((gs, k, a, b) :: Gl) out = M :: Ms ∧ 0 < lastD M Ms ∧
    nthB (valsG v ((gs, k, a, b) :: Gl)) out = majZ (totP (lbs v ((gs, k, a, b) :: Gl)))
      (nest (M :: Ms) (Int.ofNat (md (lastD M Ms)
        (LibAccMagNof.cntT (nthB v) (expand (natP (lastD M Ms) (polQ v ((gs, k, a, b) :: Gl) out))))))) := by
  have hv := bt_value v _ hS out hbad
  have hA : AllPos (modsQ v ((gs, k, a, b) :: Gl) out) :=
    allPos_foldAu _ _ (allM2_parL2 _ _ (shM2_shG _ hS))
  generalize hq : modsQ v ((gs, k, a, b) :: Gl) out = ms at hA
  match ms, hq, hA with
  | M :: Ms, hq, hA =>
    have hp : 0 < lastD M Ms := lastD_pos Ms M hA
    refine ⟨M, Ms, rfl, hp, ?_⟩
    have e1 : modsQ v ((gs, k, a, b) :: Gl) out = M :: Ms := hq
    unfold modsQ at e1
    rw [hv, e1, nest_emd _ Ms M hp]
    show _ = majZ _ (nest (M :: Ms) (Int.ofNat (md (lastD M Ms) (LibAccMagNof.cntT (nthB v) (expand (natP (lastD M Ms) (polQ v _ out)))))))
    rw [cnt_expand, ← emd_eval _ hp, ← evalI_vB]; rfl

end LibAccSeedSym

#print axioms LibAccSeedSym.bmod_emd
#print axioms LibAccSeedSym.nest_emd
#print axioms LibAccSeedSym.lastD_pos
#print axioms LibAccSeedSym.allPos_foldAu
#print axioms LibAccSeedSym.evalI_vB
#print axioms LibAccSeedSym.bt_sym
