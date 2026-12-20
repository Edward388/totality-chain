/-
  lib/acc/AccDepthBd.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S2 (a) depth_seed of window 5):
  folding with explicit degree and norm bounds. Each layer comes with bounds (E, B): every gate polynomial of the layer
  has degree ≤ E and norm ≤ B (1 ≤ B). The amplification depth of a layer is taken from the running norm bound N,
  J = depth (2 N), so the moduli (k+1)^(2^J) are explicit functions of the bounds; the bounds follow the recursion
  D' = D · (3^J · E), N' = N · (aN J B)^D (Dfun, Nfun). The folded polynomial does not depend on x.
    foldB, DNfun, BdOK              folding with bounds, the bound recursion, the per-layer bound hypothesis
    foldB_bound                     degLe (Dfun) P ∧ norm P ≤ Nfun
    foldB_value                     at good layers: r (values of the top) = nest Ms (P (values of the bottom))
    depth_seed                      S2 (a): ∃ P h, degLe D P ∧ norm P ≤ N ∧ ∀ x good, evLC n C x = xb (h (P (emb x))) flag
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepthSeed
import lib.acc.AccDegI
import lib.acc.AccGateDeg

namespace LibAccDepthBd
open LibMod LibInt LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI
  LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed

def hdB (Bd : List (Nat × Nat)) : Nat × Nat :=
  match Bd with
  | [] => (0, 1)
  | b :: _ => b

def tlB (Bd : List (Nat × Nat)) : List (Nat × Nat) :=
  match Bd with
  | [] => []
  | _ :: Bd => Bd

/-- fold r (degree ≤ D, norm ≤ N) down through T with the layer bounds Bd: polynomial and moduli (top first). -/
def foldB : List Lay → List (Nat × Nat) → Nat → Nat → PolI → PolI × List Nat
  | [], _, _, _, r => (r, [])
  | (gs, k, s) :: T, Bd, D, N, r =>
    ((foldB T (tlB Bd) (D * (3 ^ depth (2 * N) * (hdB Bd).1)) (N * aN (depth (2 * N)) (hdB Bd).2 ^ D)
        (substI (fun i => ampI (depth (2 * N)) (gQ k gs s i)) r)).1,
     sqNat (k + 1) (depth (2 * N)) ::
      (foldB T (tlB Bd) (D * (3 ^ depth (2 * N) * (hdB Bd).1)) (N * aN (depth (2 * N)) (hdB Bd).2 ^ D)
        (substI (fun i => ampI (depth (2 * N)) (gQ k gs s i)) r)).2)

/-- the final degree and norm bounds. -/
def DNfun : List Lay → List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], _, D, N => (D, N)
  | _ :: T, Bd, D, N =>
    DNfun T (tlB Bd) (D * (3 ^ depth (2 * N) * (hdB Bd).1)) (N * aN (depth (2 * N)) (hdB Bd).2 ^ D)

/-- every layer's gate polynomials obey its bounds. -/
def BdOK : List Lay → List (Nat × Nat) → Prop
  | [], _ => True
  | (gs, k, s) :: T, Bd => (1 ≤ (hdB Bd).2 ∧ ∀ i, degLe (hdB Bd).1 (gQ k gs s i) ∧ norm (gQ k gs s i) ≤ (hdB Bd).2) ∧
      BdOK T (tlB Bd)

/-- **Degree and norm of the folded polynomial.** -/
theorem foldB_bound : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat) (r : PolI), BdOK T Bd →
    degLe D r → norm r ≤ N → degLe (DNfun T Bd D N).1 (foldB T Bd D N r).1 ∧ norm (foldB T Bd D N r).1 ≤ (DNfun T Bd D N).2
  | [], _, _, _, _, _, hd, hn => ⟨hd, hn⟩
  | (gs, k, s) :: T, Bd, _, N, r, ⟨⟨hB, hQ⟩, hT⟩, hd, hn =>
    foldB_bound T (tlB Bd) _ _ _ hT
      (degLe_foldI (depth (2 * N)) (gQ k gs s) (fun i => (hQ i).1) r hd)
      (Nat.le_trans (norm_foldI (depth (2 * N)) (gQ k gs s) hB (fun i => (hQ i).2) r hd)
        (Nat.mul_le_mul_right _ hn))

/-- **Folding with bounds through good layers.** -/
theorem foldB_value (v : List Bool) : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat) (r : PolI),
    GoodT v T → BdOK T Bd → degLe D r → norm r ≤ N →
    evalI r (ptL (valsT v T)) = nest (foldB T Bd D N r).2 (evalI (foldB T Bd D N r).1 (ptL v))
  | [], _, _, _, _, _, _, _, _ => rfl
  | (gs, k, s) :: T, Bd, D, N, r, ⟨⟨hk, hp, hg⟩, hT⟩, ⟨⟨hB, hQ⟩, hBT⟩, hd, hn => by
    have hm2 : 2 ≤ k + 1 := Nat.succ_le_succ hk
    have hval := gQ_val hk hp gs s (valsT v T) hg
    have h01 : ∀ i, bmod (k + 1) (evalI (gQ k gs s i) (ptL (valsT v T))) = 0 ∨
        bmod (k + 1) (evalI (gQ k gs s i) (ptL (valsT v T))) = 1 := fun i => by
      rw [hval i]; exact ptL_01 _ i
    have hN : 2 * norm r < sqNat (k + 1) (depth (2 * N)) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hn) (fold_depth hm2 N)
    have hf := fold_stepI (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm2) (depth (2 * N)) (gQ k gs s)
      (ptL (valsT v T)) h01 r hN
    have hc : evalI r (fun i => bmod (k + 1) (evalI (gQ k gs s i) (ptL (valsT v T)))) =
        evalI r (ptL (evLayer (valsT v T) gs)) := evalI_congr hval r
    have ih := foldB_value v T (tlB Bd) (D * (3 ^ depth (2 * N) * (hdB Bd).1)) (N * aN (depth (2 * N)) (hdB Bd).2 ^ D)
      (substI (fun i => ampI (depth (2 * N)) (gQ k gs s i)) r) hT hBT
      (degLe_foldI (depth (2 * N)) (gQ k gs s) (fun i => (hQ i).1) r hd)
      (Nat.le_trans (norm_foldI (depth (2 * N)) (gQ k gs s) hB (fun i => (hQ i).2) r hd)
        (Nat.mul_le_mul_right _ hn))
    show evalI r (ptL (evLayer (valsT v T) gs)) =
      bmod (sqNat (k + 1) (depth (2 * N)))
        (nest (foldB T (tlB Bd) (D * (3 ^ depth (2 * N) * (hdB Bd).1)) (N * aN (depth (2 * N)) (hdB Bd).2 ^ D)
          (substI (fun i => ampI (depth (2 * N)) (gQ k gs s i)) r)).2
          (evalI (foldB T (tlB Bd) (D * (3 ^ depth (2 * N) * (hdB Bd).1)) (N * aN (depth (2 * N)) (hdB Bd).2 ^ D)
            (substI (fun i => ampI (depth (2 * N)) (gQ k gs s i)) r)).1 (ptL v)))
    rw [← hc, ← hf, ih]

/-- the reading function of the seeds: nested residues, then 1 → true. -/
def hOf (Ms : List Nat) (y : Int) : Bool := readB (nest Ms y)

theorem norm_varI1 (w : Nat) : norm (varI w) ≤ 1 := Nat.le_of_eq (norm_varI w)

/-- **S2 (a) depth_seed:** for fixed per-layer seeds (in T) there are a polynomial P and a reading function h, not
    depending on x, with degLe (Dfun) P, norm P ≤ Nfun, and evLC n C x = xb (h (P (emb x))) flag at every x where all
    layers are good. -/
theorem depth_seed (n : Nat) (C : LCo) (T : List Lay) (Bd : List (Nat × Nat)) (hC : C.1 = revL (gatesOf T))
    (hBd : BdOK T Bd) :
    ∃ (P : PolI) (h : Int → Bool), degLe (DNfun T Bd 1 1).1 P ∧ norm P ≤ (DNfun T Bd 1 1).2 ∧
      ∀ x : Nat → Bool, GoodT (varL n x) T → evLC n C x = xb (h (evalI P (emb n x))) C.2.2 :=
  match foldB_bound T Bd 1 1 (varI C.2.1) hBd (degLe_varI C.2.1) (norm_varI1 C.2.1) with
  | ⟨hd, hn⟩ =>
    ⟨(foldB T Bd 1 1 (varI C.2.1)).1, hOf (foldB T Bd 1 1 (varI C.2.1)).2, hd, hn, fun x hG => by
      have h := foldB_value (varL n x) T Bd 1 1 (varI C.2.1) hG hBd (degLe_varI C.2.1) (norm_varI1 C.2.1)
      rw [evalI_varI] at h
      unfold hOf emb
      rw [← h]
      show xb (nthB (evLayers (varL n x) C.1) C.2.1) C.2.2 =
        xb (readB (Int.ofNat (bv (nthB (valsT (varL n x) T) C.2.1)))) C.2.2
      rw [readB_vB, hC, evLayers_revL]⟩

end LibAccDepthBd

#print axioms LibAccDepthBd.foldB_bound
#print axioms LibAccDepthBd.foldB_value
#print axioms LibAccDepthBd.norm_varI1
#print axioms LibAccDepthBd.depth_seed
