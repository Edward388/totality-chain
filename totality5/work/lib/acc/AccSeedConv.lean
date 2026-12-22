/-
  lib/acc/AccSeedConv.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the
  Beigel–Tarui value theorem for the side-by-side construction. For a layered ACC0 circuit Gl (static conditions
  StatOK) and an input v, if more than half of the seeds are good then the value of wire out is the majority of
  nested residues of ONE polynomial in the input bits, folded once over all seeds (Beigel–Tarui Lemma 2.5 + 2.8).
    shG, shape_toG, shM2_shG, statT_layT      the per-seed layers have a common shape and static conditions
    botG_parL2                                the bottom point of the side-by-side layers is the side-by-side bottoms
    bt_value       nthB (valsG v Gl) out = majZ (#seeds) (nest (moduli) (evalI (renI (dec ·).2 P) (ptL v)))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedMaj

namespace LibAccSeedConv
open LibAccEvalI LibAccGateI LibAccDepthSeed LibAccFoldA LibAccWirePol LibAccSeedTop LibAccListed
  LibAccRSCount LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTopMajC LibAccLayerC LibAccMultilin
  LibAccFoldGen LibAccFoldStep LibAccFoldAuto LibAccSeedPar LibAccSeedPar2 LibAccSeedLay LibAccSeedMaj LibAccSubstI

def shG : GL → List (Nat × Nat)
  | [] => []
  | (_, k, _, _) :: Gl => (k + 1, 0) :: shG Gl

theorem shape_toG (v : List Bool) : ∀ (Gl : GL) (s : List (List (List Nat))), Shape2 (shG Gl) (toG v (layT Gl s))
  | [], _ => rfl
  | (_, _, _, _) :: Gl, s => ⟨_, _, _, rfl, shape_toG v Gl (tlS s)⟩

theorem shM2_shG : ∀ Gl : GL, StatOK Gl → ShM2 (shG Gl)
  | [], _ => trivial
  | (_, _, _, _) :: Gl, ⟨⟨hk, _, _⟩, hS⟩ => ⟨Nat.succ_le_succ hk, shM2_shG Gl hS⟩

theorem statT_layT : ∀ (Gl : GL) (s : List (List (List Nat))), StatOK Gl → StatT (layT Gl s)
  | [], _, _ => trivial
  | (_, _, _, _) :: Gl, s, ⟨h, hS⟩ => ⟨h, statT_layT Gl (tlS s) hS⟩

theorem botG_parL2 : ∀ (sh : List (Nat × Nat)) (f : Nat → List LayG) (w b : Nat → Nat → Int),
    (∀ σ, Shape2 sh (f σ)) → (∀ σ i, botG (w σ) (f σ) i = b σ i) → ∀ i, botG (parQ w) (parL2 sh f) i = parQ b i
  | [], f, w, b, hS, hb, i => by
    show w (dec i).1 (dec i).2 = b (dec i).1 (dec i).2
    have e : f (dec i).1 = [] := hS (dec i).1
    have := hb (dec i).1 (dec i).2
    rw [e] at this
    exact this
  | (m, j) :: sh, f, w, b, hS, hb, i => by
    show botG (parQ (fun σ => (hdG (f σ)).2.2.2)) (parL2 sh (fun σ => tlG (f σ))) i = parQ b i
    have key : ∀ σ, ∃ Q p T, f σ = (m, j, Q, p) :: T ∧ Shape2 sh T := hS
    refine botG_parL2 sh (fun σ => tlG (f σ)) (fun σ => (hdG (f σ)).2.2.2) b (fun σ => match key σ with
      | ⟨Q, p, T, e, hT⟩ => by rw [e]; exact hT) (fun σ i => match key σ with
      | ⟨Q, p, T, e, _⟩ => by
        have := hb σ i
        rw [e] at this; rw [e]; exact this) i

def fS (v : List Bool) (Gl : GL) (σ : Nat) : List LayG := toG v (layT Gl (nthD [] (seedL (lbs v Gl)) σ))

def nS (v : List Bool) (Gl : GL) : Nat := (seedL (lbs v Gl)).length

/-- **Beigel–Tarui value theorem (side-by-side form).** -/
theorem bt_value (v : List Bool) (Gl : GL) (hS : StatOK Gl) (out : Nat)
    (hbad : 2 * cntP (lbs v Gl) (badS (lbs v Gl)) < totP (lbs v Gl)) :
    nthB (valsG v Gl) out = majZ (totP (lbs v Gl))
      (nest (foldAu (parL2 (shG Gl) (fS v Gl)) (topR2 out (nS v Gl))).2
        (evalI (renI (fun i => (dec i).2) (foldAu (parL2 (shG Gl) (fS v Gl)) (topR2 out (nS v Gl))).1) (ptL v))) := by
  rw [← seed_maj v Gl hS out hbad]
  have hv := par_value2 (shG Gl) (shM2_shG Gl hS) (fS v Gl) (wS v Gl)
    (fun σ => shape_toG v Gl _) (fun σ => reads_toG v _ (statT_layT Gl _ hS)) out (nS v Gl)
  have hp : evalI (foldAu (parL2 (shG Gl) (fS v Gl)) (topR2 out (nS v Gl))).1
      (botG (parQ (wS v Gl)) (parL2 (shG Gl) (fS v Gl))) =
      evalI (renI (fun i => (dec i).2) (foldAu (parL2 (shG Gl) (fS v Gl)) (topR2 out (nS v Gl))).1) (ptL v) := by
    rw [evalI_renI]
    exact evalI_congr (fun i => botG_parL2 (shG Gl) (fS v Gl) (wS v Gl) (fun _ => ptL v)
      (fun σ => shape_toG v Gl _) (fun σ i => congrFun (botG_toG v _ (wS v Gl σ) rfl) i) i) _
  show majZ (totP (lbs v Gl)) (sumO (wS v Gl) out (nS v Gl)) = _
  rw [hv, hp]

end LibAccSeedConv

#print axioms LibAccSeedConv.shape_toG
#print axioms LibAccSeedConv.shM2_shG
#print axioms LibAccSeedConv.statT_layT
#print axioms LibAccSeedConv.botG_parL2
#print axioms LibAccSeedConv.bt_value
