/-
  lib/acc/AccGateRare.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S2 (b) of window 5): the seed count
  hypothesis for the gates of a layered circuit. An OR or AND gate whose wire list has length n is wrong on at most a
  1/p^t fraction of the seed tuples TupB p n t (orBad_rare, andBad_rare); modK and passK gates are never wrong. So a
  layer whose OR/AND gates all have fan-in exactly n is AllRare, and layer_rate turns 2 L G < p^t into the per-layer
  rate of AccGoodMajor.
    len_rangeFrom, gate_rare, FanEq, layer_rare, rate_of_fan
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTopMajC

namespace LibAccGateRare
open LibAccRSCount LibAccRSRounds LibAccUnion LibAccGoodSeed LibAccRSFail LibAccSeedMatch LibAccGoodMajor
  LibAccLayerC LibAccGateI LibAccGatePolL LibAccTopMajC

theorem len_rangeFrom : ∀ (i c : Nat), (rangeFrom i c).length = c
  | _, 0 => rfl
  | i, c + 1 => by show (rangeFrom (i + 1) c).length + 1 = c + 1; rw [len_rangeFrom (i + 1) c]

/-- OR and AND gates have exactly n wires. -/
def FanOK (n : Nat) (g : LG) : Prop :=
  match g.1 with
  | .andK => g.2.length = n
  | .orK => g.2.length = n
  | .passK => True
  | .modK _ _ => True

/-- **One gate is rarely wrong.** -/
theorem gate_rare {p : Nat} (hp : 0 < p) (k : Nat) (hpk : p = k + 1) (vals : List Bool) (n t : Nat) (g : LG)
    (hn : FanOK n g) : p ^ t * cntT p n t (gateBad k g vals) ≤ p ^ (n * t) := by
  rw [hpk] at hp ⊢
  match g with
  | (.andK, ws) =>
    have h := andBad_rare hp (nthB (wvals vals ws)) (rangeFrom 0 ws.length) t
    have hn' : ws.length = n := hn
    rw [len_rangeFrom] at h
    rw [← hn']
    exact h
  | (.orK, ws) =>
    have h := orBad_rare hp (lB (nthB (wvals vals ws)) (rangeFrom 0 ws.length)) t
    have hn' : ws.length = n := hn
    rw [len_lB, len_rangeFrom] at h
    rw [← hn']
    exact h
  | (.passK, ws) =>
    show (k + 1) ^ t * cntT (k + 1) n t (fun _ => 0) ≤ _
    rw [cntT_zero, Nat.mul_zero]; exact Nat.zero_le _
  | (.modK _ _, ws) =>
    show (k + 1) ^ t * cntT (k + 1) n t (fun _ => 0) ≤ _
    rw [cntT_zero, Nat.mul_zero]; exact Nat.zero_le _

def FanEq (n : Nat) : List LG → Prop
  | [] => True
  | g :: gs => FanOK n g ∧ FanEq n gs

theorem len_gbadL (k : Nat) (vals : List Bool) : ∀ gs : List LG, (gbadL k vals gs).length = gs.length
  | [] => rfl
  | _ :: gs => by show (gbadL k vals gs).length + 1 = gs.length + 1; rw [len_gbadL k vals gs]

/-- **A layer with uniform fan-in is AllRare.** -/
theorem layer_rare (k : Nat) (vals : List Bool) (n t : Nat) :
    ∀ gs : List LG, FanEq n gs → AllRare (k + 1) n t (gbadL k vals gs)
  | [], _ => trivial
  | g :: gs, ⟨h1, h2⟩ => ⟨gate_rare (Nat.succ_pos k) k rfl vals n t g h1, layer_rare k vals n t gs h2⟩

/-- **The per-layer rate from fan-in and size:** 2 L G < (k+1)^t. -/
theorem rate_of_fan (k : Nat) (vals : List Bool) (n t L : Nat) (gs : List LG) (hF : FanEq n gs)
    (hG : 2 * L * gs.length < (k + 1) ^ t) :
    2 * L * cntT (k + 1) n t (anyI (gbadL k vals gs)) < (k + 1) ^ (n * t) := by
  have hG' : 2 * L * (gbadL k vals gs).length < (k + 1) ^ t := by rw [len_gbadL]; exact hG
  exact layer_rate (Nat.succ_pos k) n t L _ (layer_rare k vals n t gs hF) hG'

/-- every layer: uniform fan-in n and 2 L G < (k+1)^t. -/
def FanAll (L : Nat) : GL → Prop
  | [] => True
  | (gs, k, n, t) :: Gl => (FanEq n gs ∧ 2 * L * gs.length < (k + 1) ^ t) ∧ FanAll L Gl

theorem rate_lbs (v : List Bool) (L : Nat) : ∀ Gl : GL, FanAll L Gl → Rate L (lbs v Gl)
  | [], _ => trivial
  | (gs, k, n, t) :: Gl, ⟨⟨hF, hG⟩, h⟩ => ⟨rate_of_fan k (valsG v Gl) n t L gs hF hG, rate_lbs v L Gl h⟩

theorem pos_lbs (v : List Bool) : ∀ Gl : GL, PosP (lbs v Gl)
  | [] => trivial
  | (_, _, _, _) :: Gl => ⟨Nat.succ_pos _, pos_lbs v Gl⟩

theorem len_lbs (v : List Bool) : ∀ Gl : GL, (lbs v Gl).length = Gl.length
  | [] => rfl
  | _ :: Gl => by show (lbs v Gl).length + 1 = Gl.length + 1; rw [len_lbs v Gl]

/-- **S2 (b) for a layered circuit:** with uniform fan-in per layer and 2 L G < (k+1)^t (L layers), fewer than half
    of the seed lists are bad at every x. -/
theorem good_major_circ (v : List Bool) (Gl : GL) (hF : FanAll Gl.length Gl) :
    2 * cntP (lbs v Gl) (badS (lbs v Gl)) < totP (lbs v Gl) := by
  have hR := rate_lbs v Gl.length Gl hF
  rw [← len_lbs v Gl] at hR
  exact good_major_gen (lbs v Gl) (pos_lbs v Gl) hR

end LibAccGateRare

#print axioms LibAccGateRare.len_rangeFrom
#print axioms LibAccGateRare.gate_rare
#print axioms LibAccGateRare.len_gbadL
#print axioms LibAccGateRare.layer_rare
#print axioms LibAccGateRare.rate_of_fan
#print axioms LibAccGateRare.rate_lbs
#print axioms LibAccGateRare.pos_lbs
#print axioms LibAccGateRare.len_lbs
#print axioms LibAccGateRare.good_major_circ
