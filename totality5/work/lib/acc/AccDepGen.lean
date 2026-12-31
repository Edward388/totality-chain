import lib.acc.AccDep4Red
/-
  lib/acc/AccDepGen.lean — T46 shared library, P vs NP cell 5' (round 417, wall W60: arbitrary depth). A MOD_6 circuit
  of any depth is a bottom layer (ab, hb) plus a list of layers (R, w, h): gate i of a layer outputs
  h i (sum_{t<R} w i t * v t mod 6) from the values v of the layer below (up). up_congr: equal inputs give equal
  outputs (pointwise, no funext). red_gen: under a block substitution meeting the depth-3 hypotheses, a circuit with
  layers (R, wm, hm) :: L computing MOD_q on n inputs becomes the circuit with bottom (WzA, hbZ) and layers L computing
  MOD_q on K inputs; its bottom wires are at most the wires of the first middle layer (AccDep4Red.zw_le). m4v_up,
  mv_up: the depth-3 and depth-4 circuits are the cases of one and two layers.
    up_congr, up_cons, mv_up, m4v_up, red_gen
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDepGen
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccBlockSub (sub colsum md_sub_congr)
open LibAccDep3Red (bv mv)
open LibAccDep4Red (m4v WzA hbZ mid_bv)

/-- a layer: fan-in range, weights, output maps. -/
abbrev Lay := Nat × (Nat → Nat → Nat) × (Nat → Nat → Nat)

def lay (R : Nat) (w h : Nat → Nat → Nat) (v : Nat → Nat) : Nat → Nat :=
  fun i => h i (md 6 (gsum (fun t => w i t * v t) R))

/-- values of the top layer from the values v of the bottom gates. -/
def up : List Lay → (Nat → Nat) → Nat → Nat
  | [], v => v
  | (R, w, h) :: L, v => up L (lay R w h v)

/-- circuit output test: the top MOD_6 gate over r gates of the last layer. -/
def outT (T : Nat → Bool) (r : Nat) (L : List Lay) (v : Nat → Nat) : Bool := T (md 6 (gsum (up L v) r))

theorem up_congr : ∀ (L : List Lay) (v v' : Nat → Nat), (∀ t, v t = v' t) → ∀ i, up L v i = up L v' i
  | [], _, _, h, i => h i
  | (R, w, h) :: L, v, v', e, i =>
    up_congr L (lay R w h v) (lay R w h v') (fun i1 => by
      show h i1 (md 6 (gsum (fun t => w i1 t * v t) R)) = h i1 (md 6 (gsum (fun t => w i1 t * v' t) R))
      rw [gsum_congr _ (fun t => w i1 t * v' t) R (fun t _ => by rw [e t])]) i

theorem up_cons (R : Nat) (w h : Nat → Nat → Nat) (L : List Lay) (v : Nat → Nat) (i : Nat) :
    up ((R, w, h) :: L) v i = up L (lay R w h v) i := rfl

theorem mv_up (n R : Nat) (ab hb wm hm : Nat → Nat → Nat) (i : Nat) (x : Nat → Bool) :
    mv n R ab hb wm hm i x = up [(R, wm, hm)] (fun t => bv n ab hb t x) i := rfl

theorem m4v_up (n R R1 : Nat) (ab hb wm hm wm2 hm2 : Nat → Nat → Nat) (i : Nat) (x : Nat → Bool) :
    m4v n R R1 ab hb wm hm wm2 hm2 i x = up [(R, wm, hm), (R1, wm2, hm2)] (fun t => bv n ab hb t x) i := rfl

/-- **Depth d+1 to depth d under a block substitution.** -/
theorem red_gen (Q n R r K : Nat) (ab hb wm hm : Nat → Nat → Nat) (L : List Lay) (T : Nat → Bool) (bl kt : Nat → Nat)
    (hc : ∀ x, outT T r ((R, wm, hm) :: L) (fun t => bv n ab hb t x) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (hK : ∀ j, j < n → bl j ≤ K) (hkt : ∀ t, t < R → kt t < K)
    (h0 : ∀ t, t < R → ∀ k, k < K → k ≠ kt t → md 6 (colsum (ab t) bl n k) = 0)
    (h1 : ∀ k, k < K → md (Q + 1) (colsum (fun _ => 1) bl n k) = md (Q + 1) 1) :
    ∀ z, outT T r L (fun i1 => bv K (WzA n R ab hb wm bl kt) (hbZ R hb wm hm) i1 z)
      = Nat.beq (md (Q + 1) (sw (fun _ => 1) z K)) 0 := by
  intro z
  have e : gsum (up ((R, wm, hm) :: L) (fun t => bv n ab hb t (sub bl z))) r
      = gsum (up L (fun i1 => bv K (WzA n R ab hb wm bl kt) (hbZ R hb wm hm) i1 z)) r :=
    gsum_congr _ _ r (fun i _ => up_congr L _ _
      (fun i1 => mid_bv n R K ab hb wm hm bl kt hK hkt h0 i1 z) i)
  show T (md 6 (gsum (up L (fun i1 => bv K (WzA n R ab hb wm bl kt) (hbZ R hb wm hm) i1 z)) r)) = _
  rw [← e]
  exact (hc (sub bl z)).trans (by rw [md_sub_congr (Q + 1) (Nat.succ_pos Q) bl n K hK h1 z])

end LibAccDepGen

#print axioms LibAccDepGen.up_congr
#print axioms LibAccDepGen.up_cons
#print axioms LibAccDepGen.mv_up
#print axioms LibAccDepGen.m4v_up
#print axioms LibAccDepGen.red_gen
