/-
  lib/acc/AccDepthSeed.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S2 (a) depth_seed of window 5,
  answer of 2026-12-19), value part. A layered circuit is folded from the top down, one layer at a time: the
  polynomial r over the values of a layer is composed with the amplified gate polynomials of that layer (prime k + 1,
  one seed tuple s for the whole layer) by fold_stepI, with amplification depth j = depth (2 norm r); this gives
  modulus M = (k+1)^(2^j). After all layers, r (values of the top) = nest [M_top, …, M_1] (P (emb x)), nest being the
  nested balanced residues. Starting from the output wire, evLC n C x = xb flag (readB (nest Ms (evalI P (emb n x))))
  whenever every layer is good at the values of the layer below (GoodT: k ≥ 1, k + 1 prime, every modK gate of the
  layer uses k + 1, every gate's bad-seed indicator vanishes).
    Lay, gQ, foldL, nest, valsT, GoodT      top-first list of (gates, k, seed); folding; nested residues
    gQ_val                                  bmod (k+1) (gQ … i) = value of gate i (or 0 beyond the layer)
    fold_value                              r (values of the top) = nest Ms (P (values of the bottom))
    revL, evLayers_revL, depth_seed_value   the statement for a layered circuit with C.1 = revL (gates of T)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGatePolL
import lib.acc.AccFoldI
import lib.acc.AccAmpDepth

namespace LibAccDepthSeed
open LibMod LibInt LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI
  LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL

/-- one layer for folding: its gates, its prime k + 1, its seed tuple. -/
abbrev Lay := List LG × Nat × List (List Nat)

/-- gate polynomials of a layer, indexed by gate number (zero beyond the layer). -/
def gQ (k : Nat) (gs : List LG) (s : List (List Nat)) (i : Nat) : PolI :=
  match nthL gs i with
  | some g => gatePol k g s
  | none => []

/-- fold r down through the layers (top first): the final polynomial and the moduli (top first). -/
def foldL : List Lay → PolI → PolI × List Nat
  | [], r => (r, [])
  | (gs, k, s) :: T, r =>
    ((foldL T (substI (fun i => ampI (depth (2 * norm r)) (gQ k gs s i)) r)).1,
     sqNat (k + 1) (depth (2 * norm r)) :: (foldL T (substI (fun i => ampI (depth (2 * norm r)) (gQ k gs s i)) r)).2)

/-- nested balanced residues, outermost first. -/
def nest : List Nat → Int → Int
  | [], y => y
  | M :: Ms, y => bmod M (nest Ms y)

/-- values of the top layer of T (top first) over the bottom values v. -/
def valsT (v : List Bool) : List Lay → List Bool
  | [] => v
  | (gs, _, _) :: T => evLayer (valsT v T) gs

/-- every layer is good at the values of the layer below. -/
def GoodT (v : List Bool) : List Lay → Prop
  | [] => True
  | (gs, k, s) :: T => (1 ≤ k ∧ Prime1 k ∧ ∀ i g, nthL gs i = some g →
      (∀ p e, g.1 = GK.modK p e → p = k + 1) ∧ gateBad k g (valsT v T) s = 0) ∧ GoodT v T

theorem bInt_vB (b : Bool) : bInt b = Int.ofNat (bv b) := by cases b <;> rfl

theorem nthB_none (vals : List Bool) : ∀ (gs : List LG) (i : Nat), nthL gs i = none → nthB (evLayer vals gs) i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => nomatch h
  | _ :: gs, i + 1, h => nthB_none vals gs i h

/-- **A layer's gate polynomials read the layer's values.** -/
theorem gQ_val {k : Nat} (hk : 1 ≤ k) (hp : Prime1 k) (gs : List LG) (s : List (List Nat)) (vals : List Bool)
    (hg : ∀ i g, nthL gs i = some g → (∀ p e, g.1 = GK.modK p e → p = k + 1) ∧ gateBad k g vals s = 0) (i : Nat) :
    bmod (k + 1) (evalI (gQ k gs s i) (ptL vals)) = ptL (evLayer vals gs) i := by
  unfold gQ
  cases h : nthL gs i with
  | some g =>
    show bmod (k + 1) (evalI (gatePol k g s) (ptL vals)) = vB (nthB (evLayer vals gs)) i
    rw [gate_ok hk hp g s vals (hg i g h).1 (hg i g h).2]
    show bInt (evG vals g) = Int.ofNat (bv (nthB (evLayer vals gs) i))
    rw [nthB_evLayer vals gs i g h, bInt_vB]
  | none =>
    show bmod (k + 1) (bInt false) = Int.ofNat (bv (nthB (evLayer vals gs) i))
    rw [bmod_bInt hk false, nthB_none vals gs i h]
    rfl

theorem ptL_01 (vals : List Bool) (i : Nat) : ptL vals i = 0 ∨ ptL vals i = 1 := by
  show Int.ofNat (bv (nthB vals i)) = 0 ∨ Int.ofNat (bv (nthB vals i)) = 1
  cases nthB vals i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Folding through good layers.** -/
theorem fold_value (v : List Bool) : ∀ (T : List Lay) (r : PolI), GoodT v T →
    evalI r (ptL (valsT v T)) = nest (foldL T r).2 (evalI (foldL T r).1 (ptL v))
  | [], _, _ => rfl
  | (gs, k, s) :: T, r, ⟨⟨hk, hp, hg⟩, hT⟩ => by
    have hm2 : 2 ≤ k + 1 := Nat.succ_le_succ hk
    have hval := gQ_val hk hp gs s (valsT v T) hg
    have h01 : ∀ i, bmod (k + 1) (evalI (gQ k gs s i) (ptL (valsT v T))) = 0 ∨
        bmod (k + 1) (evalI (gQ k gs s i) (ptL (valsT v T))) = 1 := fun i => by
      rw [hval i]; exact ptL_01 _ i
    have hf := fold_stepI (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm2) (depth (2 * norm r)) (gQ k gs s)
      (ptL (valsT v T)) h01 r (fold_depth hm2 (norm r))
    have hc : evalI r (fun i => bmod (k + 1) (evalI (gQ k gs s i) (ptL (valsT v T)))) =
        evalI r (ptL (evLayer (valsT v T) gs)) := evalI_congr hval r
    have ih := fold_value v T (substI (fun i => ampI (depth (2 * norm r)) (gQ k gs s i)) r) hT
    show evalI r (ptL (evLayer (valsT v T) gs)) =
      bmod (sqNat (k + 1) (depth (2 * norm r)))
        (nest (foldL T (substI (fun i => ampI (depth (2 * norm r)) (gQ k gs s i)) r)).2
          (evalI (foldL T (substI (fun i => ampI (depth (2 * norm r)) (gQ k gs s i)) r)).1 (ptL v)))
    rw [← hc, ← hf, ih]

/-! ## The statement for a layered circuit. -/

def gatesOf : List Lay → List (List LG)
  | [] => []
  | (gs, _, _) :: T => gs :: gatesOf T

/-- reverse (own recursion). -/
def revL : List (List LG) → List (List LG)
  | [] => []
  | L :: Ls => revL Ls ++ [L]

theorem evLayers_revL (v : List Bool) : ∀ T : List Lay, evLayers v (revL (gatesOf T)) = valsT v T
  | [] => rfl
  | (gs, _, _) :: T => by
    show evLayers v (revL (gatesOf T) ++ [gs]) = evLayer (valsT v T) gs
    rw [evLayers_app, evLayers_revL v T]
    rfl

/-- 1 → true, everything else → false. -/
def readB (z : Int) : Bool := Nat.beq (Int.toNat z) 1

theorem readB_vB (b : Bool) : readB (Int.ofNat (bv b)) = b := by cases b <;> rfl

/-- the input point: x 0, …, x (n-1) as 0/1, zero beyond. -/
def emb (n : Nat) (x : Nat → Bool) : Nat → Int := ptL (varL n x)

/-- the polynomial and moduli of the seeds in T for the output wire w. -/
def polOf (T : List Lay) (w : Nat) : PolI := (foldL T (varI w)).1
def modsOf (T : List Lay) (w : Nat) : List Nat := (foldL T (varI w)).2

/-- **depth_seed, value part:** at seeds good for x, the circuit reads off one polynomial through nested residues. -/
theorem depth_seed_value (n : Nat) (C : LCo) (T : List Lay) (hC : C.1 = revL (gatesOf T)) (x : Nat → Bool)
    (hG : GoodT (varL n x) T) :
    evLC n C x = xb (readB (nest (modsOf T C.2.1) (evalI (polOf T C.2.1) (emb n x)))) C.2.2 := by
  have h := fold_value (varL n x) T (varI C.2.1) hG
  rw [evalI_varI] at h
  unfold modsOf polOf emb
  rw [← h]
  show xb (nthB (evLayers (varL n x) C.1) C.2.1) C.2.2 = xb (readB (Int.ofNat (bv (nthB (valsT (varL n x) T) C.2.1)))) C.2.2
  rw [readB_vB, hC, evLayers_revL]

end LibAccDepthSeed

#print axioms LibAccDepthSeed.bInt_vB
#print axioms LibAccDepthSeed.nthB_none
#print axioms LibAccDepthSeed.gQ_val
#print axioms LibAccDepthSeed.ptL_01
#print axioms LibAccDepthSeed.fold_value
#print axioms LibAccDepthSeed.evLayers_revL
#print axioms LibAccDepthSeed.readB_vB
#print axioms LibAccDepthSeed.depth_seed_value
