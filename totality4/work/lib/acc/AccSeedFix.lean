/-
  lib/acc/AccSeedFix.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the folded
  polynomial of AccSeedSym does not depend on the input. The seed list, the layer moduli and the gate polynomials are
  the same for every input (only the points, which the fold never reads, change), so one fixed list of AND terms and
  one fixed reading function serve every input with more than half of the seeds good.
    substI_congr, SameQ, foldAu_congr     the fold only reads moduli and gate polynomials
    seedL_lbs, sameQ_parL2                the seeds and side-by-side layers agree across inputs
    polQ_fix, modsQ_fix, totP_fix         the polynomial, moduli and seed count are input-free
    bt_fixed       ∃ Ts h, every input v with 2·#bad(v) < #seeds has nthB (valsG v Gl) out = h (number of true terms of Ts)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedSym

namespace LibAccSeedFix
open LibMod LibAccEvalI LibAccBMod LibAccDepthSeed LibAccFoldA LibAccWirePol LibAccSeedTop LibAccListed
  LibAccGoodMajor LibAccTopMaj LibAccTopMajC LibAccLayerC LibAccFoldGen LibAccFoldAuto LibAccSeedPar
  LibAccSeedPar2 LibAccSeedConv LibAccNatCoef LibAccConvExpand LibAccSubstI LibAccFoldI LibAccSeedLay LibAccSeedSym
  LibAccGateI LibAccDepth2

theorem prodI_congr (Q Q' : Nat → PolI) (h : ∀ i, Q i = Q' i) : ∀ ms : List Nat, prodI Q ms = prodI Q' ms
  | [] => rfl
  | i :: ms => by show mulI (Q i) (prodI Q ms) = mulI (Q' i) (prodI Q' ms); rw [h i, prodI_congr Q Q' h ms]

theorem substI_congr (Q Q' : Nat → PolI) (h : ∀ i, Q i = Q' i) : ∀ r : PolI, substI Q r = substI Q' r
  | [] => rfl
  | (c, ms) :: r => by
    show scI c (prodI Q ms) ++ substI Q r = scI c (prodI Q' ms) ++ substI Q' r
    rw [prodI_congr Q Q' h ms, substI_congr Q Q' h r]

def SameQ : List LayG → List LayG → Prop
  | [], Ls' => Ls' = []
  | (m, _, Q, _) :: Ls, Ls' => ∃ j' Q' p' T', Ls' = (m, j', Q', p') :: T' ∧ (∀ i, Q i = Q' i) ∧ SameQ Ls T'

/-- **The fold reads only the moduli and the gate polynomials.** -/
theorem foldAu_congr : ∀ (Ls Ls' : List LayG), SameQ Ls Ls' → ∀ r, foldAu Ls r = foldAu Ls' r
  | [], _, h, _ => by rw [h]
  | (m, j, Q, p) :: Ls, _, ⟨j', Q', p', T', e, hQ, hT⟩, r => by
    rw [e]
    have hs : substI (fun i => ampI (depth2 (norm r)) (Q i)) r = substI (fun i => ampI (depth2 (norm r)) (Q' i)) r :=
      substI_congr _ _ (fun i => by rw [hQ i]) r
    show ((foldAu Ls (substI (fun i => ampI (depth2 (norm r)) (Q i)) r)).1,
        sqNat m (depth2 (norm r)) :: (foldAu Ls (substI (fun i => ampI (depth2 (norm r)) (Q i)) r)).2) =
      ((foldAu T' (substI (fun i => ampI (depth2 (norm r)) (Q' i)) r)).1,
        sqNat m (depth2 (norm r)) :: (foldAu T' (substI (fun i => ampI (depth2 (norm r)) (Q' i)) r)).2)
    rw [hs, foldAu_congr Ls T' hT]

theorem seedL_lbs (v v' : List Bool) : ∀ Gl : GL, seedL (lbs v Gl) = seedL (lbs v' Gl)
  | [] => rfl
  | (gs, k, n, t) :: Gl => by
    show consL (LibAccListed.tupL (k + 1) n t) (seedL (lbs v Gl)) = consL (LibAccListed.tupL (k + 1) n t) (seedL (lbs v' Gl))
    rw [seedL_lbs v v' Gl]

theorem sameQ_toG (v v' : List Bool) : ∀ T : List Lay, SameQ (toG v T) (toG v' T)
  | [] => rfl
  | (gs, k, s) :: T => ⟨0, gQ k gs s, ptL (valsTA v' T), toG v' T, rfl, fun _ => rfl, sameQ_toG v v' T⟩

theorem sameQ_parL2 : ∀ (sh : List (Nat × Nat)) (f f' : Nat → List LayG), (∀ σ, Shape2 sh (f σ)) →
    (∀ σ, SameQ (f σ) (f' σ)) → SameQ (parL2 sh f) (parL2 sh f')
  | [], _, _, _, _ => rfl
  | (m, j) :: sh, f, f', hS, hQ => by
    have key : ∀ σ, ∃ Q p T, f σ = (m, j, Q, p) :: T ∧ Shape2 sh T := hS
    refine ⟨j, _, _, parL2 sh (fun σ => tlG (f' σ)), rfl, fun i => ?_, ?_⟩
    · show renI (enc (dec i).1) ((hdG (f (dec i).1)).2.2.1 (dec i).2) = renI (enc (dec i).1) ((hdG (f' (dec i).1)).2.2.1 (dec i).2)
      match key (dec i).1, hQ (dec i).1 with
      | ⟨Q, p, T, e, _⟩, hq =>
        rw [e] at hq
        match hq with
        | ⟨j', Q', p', T', e', hQQ, _⟩ => rw [e, e']; show renI _ (Q _) = renI _ (Q' _); rw [hQQ]
    · refine sameQ_parL2 sh _ _ (fun σ => match key σ with
        | ⟨Q, p, T, e, hT⟩ => by rw [e]; exact hT) (fun σ => ?_)
      match key σ, hQ σ with
      | ⟨Q, p, T, e, _⟩, hq =>
        rw [e] at hq
        match hq with
        | ⟨j', Q', p', T', e', _, hT⟩ => rw [e, e']; exact hT

theorem fold_fix (v v' : List Bool) (Gl : GL) (out : Nat) :
    foldAu (parL2 (shG Gl) (fS v Gl)) (topR2 out (LibAccSeedConv.nS v Gl)) = foldAu (parL2 (shG Gl) (fS v' Gl)) (topR2 out (LibAccSeedConv.nS v' Gl)) := by
  have hn : LibAccSeedConv.nS v Gl = LibAccSeedConv.nS v' Gl := by unfold LibAccSeedConv.nS; rw [seedL_lbs v v' Gl]
  rw [hn]
  refine foldAu_congr _ _ (sameQ_parL2 _ _ _ (fun σ => shape_toG v Gl _) (fun σ => ?_)) _
  unfold fS; rw [seedL_lbs v v' Gl]; exact sameQ_toG v v' _

theorem polQ_fix (v v' : List Bool) (Gl : GL) (out : Nat) : polQ v Gl out = polQ v' Gl out := by
  unfold polQ; rw [fold_fix v v' Gl out]

theorem modsQ_fix (v v' : List Bool) (Gl : GL) (out : Nat) : modsQ v Gl out = modsQ v' Gl out := by
  unfold modsQ; rw [fold_fix v v' Gl out]

theorem totP_fix (v v' : List Bool) (Gl : GL) : totP (lbs v Gl) = totP (lbs v' Gl) := by
  unfold totP; rw [listed_cntP, listed_cntP, seedL_lbs v v' Gl]

/-- **One fixed list of AND terms and one reading function for every input.** -/
theorem bt_fixed (gs : List LG) (k a b : Nat) (Gl : GL) (hS : StatOK ((gs, k, a, b) :: Gl)) (out : Nat) :
    ∃ (Ts : List (List Nat)) (h : Nat → Bool), ∀ v : List Bool,
      2 * cntP (lbs v ((gs, k, a, b) :: Gl)) (badS (lbs v ((gs, k, a, b) :: Gl))) < totP (lbs v ((gs, k, a, b) :: Gl)) →
      nthB (valsG v ((gs, k, a, b) :: Gl)) out = h (LibAccMagNof.cntT (nthB v) Ts) := by
  have hA : AllPos (modsQ [] ((gs, k, a, b) :: Gl) out) :=
    allPos_foldAu _ _ (allM2_parL2 _ _ (shM2_shG _ hS))
  generalize hq : modsQ [] ((gs, k, a, b) :: Gl) out = ms at hA
  match ms, hq, hA with
  | M :: Ms, hq, hA =>
    refine ⟨expand (natP (lastD M Ms) (polQ [] ((gs, k, a, b) :: Gl) out)),
      fun c => majZ (totP (lbs [] ((gs, k, a, b) :: Gl))) (nest (M :: Ms) (Int.ofNat (md (lastD M Ms) c))), fun v hbad => ?_⟩
    match bt_sym v gs k a b Gl hS out hbad with
    | ⟨M', Ms', e', _, hv⟩ =>
      have e2 : M' :: Ms' = M :: Ms := by rw [← e', ← hq, modsQ_fix]
      injection e2 with e3 e4
      rw [hv, e3, e4, polQ_fix v [], totP_fix v []]

end LibAccSeedFix

#print axioms LibAccSeedFix.prodI_congr
#print axioms LibAccSeedFix.substI_congr
#print axioms LibAccSeedFix.foldAu_congr
#print axioms LibAccSeedFix.seedL_lbs
#print axioms LibAccSeedFix.sameQ_toG
#print axioms LibAccSeedFix.sameQ_parL2
#print axioms LibAccSeedFix.fold_fix
#print axioms LibAccSeedFix.polQ_fix
#print axioms LibAccSeedFix.modsQ_fix
#print axioms LibAccSeedFix.totP_fix
#print axioms LibAccSeedFix.bt_fixed
