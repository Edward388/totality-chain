/-
  lib/acc/AccFoldA.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m, Beigel–Tarui order): the
  circuit approximated by its seeds. Each gate is replaced by what its polynomial reads modulo the layer prime p = k + 1:
  AND / OR by the Razborov–Smolensky tests with the layer seed (always a bit, AccOrRS.orRS_val, AccAndRS.andRS_val),
  MOD and pass gates exactly. This approximate circuit (valsTA) is what the folded polynomial computes for EVERY seed
  list, good or bad (foldB2_valueA), and it agrees with the circuit at good seed lists (valsTA_good).
    evGA, evLayerA, valsTA    approximate gate / layer / circuit values
    gate_okA, gQ_valA         every gate polynomial reads its approximate value modulo p
    StatT, foldB2_valueA      the fold reads the approximate circuit, no seed condition
    evLayerA_good, valsTA_good  good seeds: approximate = exact
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymSizeP

namespace LibAccFoldA
open LibMod LibInt LibZp LibAccMultilin LibAccFermatInd LibAccEsymB LibAccBMod LibAccEvalI LibAccGateI LibAccOrRS
  LibAccAndRS LibAccRSFail LibAccSeedMatch LibAccSubstI LibAccLayerC LibAccWirePol LibAccRSCount LibAccGatePolL
  LibAccDepthSeed LibAccFold2 LibAccFoldI LibAccDepthBd LibAccDepth2 LibAccDegI LibAccNormI LibAccFoldStep

/-- the approximate value of a gate with seed tuple s. -/
def evGA (k : Nat) (vals : List Bool) (g : LG) (s : List (List Nat)) : Bool :=
  match g.1 with
  | .andK => !anyR (k + 1) (lB (nb (nthB (wvals vals g.2))) (rangeFrom 0 g.2.length)) s
  | .orK => anyR (k + 1) (lB (nthB (wvals vals g.2)) (rangeFrom 0 g.2.length)) s
  | .passK => headB (wvals vals g.2)
  | .modK p e => modB (p ^ e) (cntB (wvals vals g.2))

def evLayerA (k : Nat) (s : List (List Nat)) (vals : List Bool) : List LG → List Bool
  | [] => []
  | g :: gs => evGA k vals g s :: evLayerA k s vals gs

def valsTA (v : List Bool) : List Lay → List Bool
  | [] => v
  | (gs, k, s) :: T => evLayerA k s (valsTA v T) gs

section
variable {k : Nat} (hk : 1 ≤ k) (hp : Prime1 k)

include hk hp in
theorem gate_okA (g : LG) (s : List (List Nat)) (vals : List Bool) (hmod : ∀ p e, g.1 = GK.modK p e → p = k + 1) :
    bmod (k + 1) (evalI (gatePol k g s) (ptL vals)) = bInt (evGA k vals g s) := by
  match g with
  | (.andK, ws) =>
    unfold gatePol; rw [evalI_wireQ]
    exact andRS_val hk hp (rangeFrom 0 ws.length) s (nthB (wvals vals ws))
  | (.orK, ws) =>
    unfold gatePol; rw [evalI_wireQ]
    exact orRS_val hk hp (rangeFrom 0 ws.length) s (nthB (wvals vals ws))
  | (.passK, ws) => exact gate_ok hk hp (.passK, ws) s vals hmod rfl
  | (.modK p e, ws) => exact gate_ok hk hp (.modK p e, ws) s vals hmod rfl

theorem nthB_evLayerA (s : List (List Nat)) (vals : List Bool) : ∀ (L : List LG) (i : Nat) (g : LG), nthL L i = some g →
    nthB (evLayerA k s vals L) i = evGA k vals g s
  | [], _, _, h => nomatch h
  | g' :: _, 0, g, h => by
    have e : g' = g := Option.some.inj h
    rw [← e]; rfl
  | _ :: L, i + 1, g, h => nthB_evLayerA s vals L i g h

theorem nthB_noneA (s : List (List Nat)) (vals : List Bool) : ∀ (gs : List LG) (i : Nat), nthL gs i = none →
    nthB (evLayerA k s vals gs) i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => nomatch h
  | _ :: gs, i + 1, h => nthB_noneA s vals gs i h

include hk hp in
theorem gQ_valA (gs : List LG) (s : List (List Nat)) (vals : List Bool)
    (hg : ∀ i g, nthL gs i = some g → ∀ p e, g.1 = GK.modK p e → p = k + 1) (i : Nat) :
    bmod (k + 1) (evalI (gQ k gs s i) (ptL vals)) = ptL (evLayerA k s vals gs) i := by
  unfold gQ
  cases h : nthL gs i with
  | some g =>
    show bmod (k + 1) (evalI (gatePol k g s) (ptL vals)) = vB (nthB (evLayerA k s vals gs)) i
    rw [gate_okA hk hp g s vals (hg i g h)]
    show bInt (evGA k vals g s) = Int.ofNat (bv (nthB (evLayerA k s vals gs) i))
    rw [nthB_evLayerA s vals gs i g h, bInt_vB]
  | none =>
    show bmod (k + 1) (bInt false) = Int.ofNat (bv (nthB (evLayerA k s vals gs) i))
    rw [bmod_bInt hk false, nthB_noneA s vals gs i h]; rfl

end

/-- static conditions of every layer: k ≥ 1, k + 1 prime, every modK gate uses k + 1. -/
def StatT : List Lay → Prop
  | [] => True
  | (gs, k, _) :: T => (1 ≤ k ∧ Prime1 k ∧ ∀ i g, nthL gs i = some g → ∀ p e, g.1 = GK.modK p e → p = k + 1) ∧ StatT T

/-- **The fold reads the approximate circuit, for every seed list.** -/
theorem foldB2_valueA (v : List Bool) : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat) (r : PolI),
    StatT T → BdOK T Bd → degLe D r → norm r ≤ N →
    evalI r (ptL (valsTA v T)) = nest (foldB2 T Bd D N r).2 (evalI (foldB2 T Bd D N r).1 (ptL v))
  | [], _, _, _, _, _, _, _, _ => rfl
  | (gs, k, s) :: T, Bd, D, N, r, ⟨⟨hk, hp, hg⟩, hT⟩, ⟨⟨hB, hQ⟩, hBT⟩, hd, hn => by
    have hm2 : 2 ≤ k + 1 := Nat.succ_le_succ hk
    have hval := gQ_valA hk hp gs s (valsTA v T) hg
    have h01 : ∀ i, bmod (k + 1) (evalI (gQ k gs s i) (ptL (valsTA v T))) = 0 ∨
        bmod (k + 1) (evalI (gQ k gs s i) (ptL (valsTA v T))) = 1 := fun i => by
      rw [hval i]; exact ptL_01 _ i
    have hN : 2 * norm r < sqNat (k + 1) (depth2 N) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hn) (fold_depth2 hm2 N)
    have hf := fold_stepI (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm2) (depth2 N) (gQ k gs s)
      (ptL (valsTA v T)) h01 r hN
    have hc : evalI r (fun i => bmod (k + 1) (evalI (gQ k gs s i) (ptL (valsTA v T)))) =
        evalI r (ptL (evLayerA k s (valsTA v T) gs)) := evalI_congr hval r
    have ih := foldB2_valueA v T (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)
      (substI (fun i => ampI (depth2 N) (gQ k gs s i)) r) hT hBT
      (degLe_foldI (depth2 N) (gQ k gs s) (fun i => (hQ i).1) r hd)
      (Nat.le_trans (norm_foldI (depth2 N) (gQ k gs s) hB (fun i => (hQ i).2) r hd)
        (Nat.mul_le_mul_right _ hn))
    show evalI r (ptL (evLayerA k s (valsTA v T) gs)) =
      bmod (sqNat (k + 1) (depth2 N))
        (nest (foldB2 T (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)
          (substI (fun i => ampI (depth2 N) (gQ k gs s i)) r)).2
          (evalI (foldB2 T (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)
            (substI (fun i => ampI (depth2 N) (gQ k gs s i)) r)).1 (ptL v)))
    rw [← hc, ← hf, ih]

theorem bInt_inj : ∀ {a b : Bool}, bInt a = bInt b → a = b
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => nomatch h
  | true, false, h => nomatch h

theorem evLayerA_good {k : Nat} (hk : 1 ≤ k) (hp : Prime1 k) (s : List (List Nat)) (vals : List Bool) :
    ∀ gs : List LG, (∀ i g, nthL gs i = some g → (∀ p e, g.1 = GK.modK p e → p = k + 1) ∧ gateBad k g vals s = 0) →
      evLayerA k s vals gs = evLayer vals gs
  | [], _ => rfl
  | g :: gs, h => by
    have h0 := h 0 g rfl
    have e : evGA k vals g s = evG vals g := bInt_inj (by
      rw [← gate_okA hk hp g s vals h0.1, gate_ok hk hp g s vals h0.1 h0.2])
    show evGA k vals g s :: evLayerA k s vals gs = evG vals g :: evLayer vals gs
    rw [e, evLayerA_good hk hp s vals gs (fun i g' h' => h (i + 1) g' h')]

/-- **At good seed lists the approximate circuit is the circuit.** -/
theorem valsTA_good (v : List Bool) : ∀ T : List Lay, GoodT v T → valsTA v T = valsT v T
  | [], _ => rfl
  | (gs, k, s) :: T, ⟨⟨hk, hp, hg⟩, hT⟩ => by
    show evLayerA k s (valsTA v T) gs = evLayer (valsT v T) gs
    rw [valsTA_good v T hT]
    exact evLayerA_good hk hp s (valsT v T) gs hg

end LibAccFoldA

#print axioms LibAccFoldA.gate_okA
#print axioms LibAccFoldA.nthB_evLayerA
#print axioms LibAccFoldA.nthB_noneA
#print axioms LibAccFoldA.gQ_valA
#print axioms LibAccFoldA.foldB2_valueA
#print axioms LibAccFoldA.bInt_inj
#print axioms LibAccFoldA.evLayerA_good
#print axioms LibAccFoldA.valsTA_good
