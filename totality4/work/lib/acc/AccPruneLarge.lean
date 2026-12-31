/-
  lib/acc/AccPruneLarge.lean — T46 shared library (P vs NP cell 5' round 1740, step "split" of the large-only reduction).
  Gates whose fan-in (nonzero weights below N) exceeds f are large. pruneL N f L sets the weights of every large gate
  to 0, so the pruned circuit has fan-in at most f everywhere (fanOK_prune) and LibAccFreeBlk / LibAccFreeLow apply
  to it. A top gate whose cone (the gates in its dependency support, layer by layer: frontOK) has only small gates
  computes the same value in the pruned circuit (front_eq). So the small-gate part of a circuit (the gates a large
  gate reads whose cone is small) is a fan-in-f circuit, gate by gate, without reordering the layers.
    smallB, pw, pruneL, frontOK, pw_ne, orN_mono, depB_prune, bnd_prune, fanOK_prune, front_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFreeLow

namespace LibAccPruneLarge
set_option autoImplicit false
open LibAccPrune (sm bI)
open LibAccW5Reach (orN)
open LibAccW5SplitG (upG layG)
open LibAccDepSup (depB bndOK)

/-- gate j of a layer with weights w is small: at most f nonzero weights below N. -/
def smallB (N f : Nat) (w : Nat → Nat → Nat) (j : Nat) : Bool :=
  Nat.ble (sm (fun t => bI (!(Nat.beq (w j t) 0))) N) f

/-- weights with the large gates set to 0. -/
def pw (N f : Nat) (w : Nat → Nat → Nat) : Nat → Nat → Nat := fun j t => cond (smallB N f w j) (w j t) 0

def pruneL (N f : Nat) : List LibAccDepGen.Lay → List LibAccDepGen.Lay
  | [] => []
  | (R, w, h) :: L => (R, pw N f w, h) :: pruneL N f L

/-- every gate in the cone of the top gate i is small. -/
def frontOK (G N f : Nat) : List LibAccDepGen.Lay → Nat → Prop
  | [], _ => True
  | (_, w, _) :: L, i => frontOK G N f L i ∧ ∀ j, j < G → depB G L i j = true → smallB N f w j = true

theorem pw_ne (N f : Nat) (w : Nat → Nat → Nat) (j t : Nat) (h : (!(Nat.beq (pw N f w j t) 0)) = true) :
    (!(Nat.beq (w j t) 0)) = true := by
  revert h
  show (!(Nat.beq (cond (smallB N f w j) (w j t) 0) 0)) = true → (!(Nat.beq (w j t) 0)) = true
  cases smallB N f w j with
  | true => exact fun x => x
  | false => exact fun x => Bool.noConfusion x

theorem orN_mono (g g' : Nat → Bool) (hg : ∀ j, g j = true → g' j = true) : ∀ n, orN g n = true → orN g' n = true
  | 0, h => h
  | n + 1, h => by
    revert h
    show (orN g n || g n) = true → (orN g' n || g' n) = true
    cases e1 : orN g n with
    | true => intro _; rw [orN_mono g g' hg n e1]; rfl
    | false =>
      cases e2 : g n with
      | true => intro _; rw [hg n e2]; cases orN g' n <;> rfl
      | false => intro h; exact Bool.noConfusion h

theorem and_intro (a b : Bool) (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl

/-- pruning only removes edges. -/
theorem depB_prune (G N f : Nat) : ∀ (L : List LibAccDepGen.Lay) (i t : Nat), depB G (pruneL N f L) i t = true →
    depB G L i t = true
  | [], _, _, h => h
  | (R, w, h) :: L, i, t, hd => by
    have a1 := LibAccDepSup.and_l hd
    have a2 := LibAccDepSup.and_r hd
    show (orN (fun j => depB G L i j && !(Nat.beq (w j t) 0)) G && Nat.blt t R) = true
    refine and_intro _ _ (orN_mono _ _ (fun j hj => ?_) G a1) a2
    exact and_intro _ _ (depB_prune G N f L i j (LibAccDepSup.and_l hj)) (pw_ne N f w j t (LibAccDepSup.and_r hj))

theorem bnd_prune (G N f : Nat) : ∀ (L : List LibAccDepGen.Lay), bndOK G L → bndOK G (pruneL N f L)
  | [], h => h
  | (_, _, _) :: L, h => ⟨h.1, bnd_prune G N f L h.2⟩

/-- **fanOK_prune**: the pruned circuit has fan-in at most f. -/
theorem fanOK_prune (N f : Nat) : ∀ (L : List LibAccDepGen.Lay), LibAccDepSize.fanOK N f (pruneL N f L)
  | [] => trivial
  | (R, w, h) :: L => ⟨fun j => by
      show sm (fun t => bI (!(Nat.beq (cond (smallB N f w j) (w j t) 0) 0))) N ≤ f
      cases e : smallB N f w j with
      | true => exact Nat.le_of_ble_eq_true e
      | false =>
        rw [LibAccPrune.sm_zero (fun t => bI (!(Nat.beq (cond false (w j t) 0) 0))) N (fun u _ => rfl)]
        exact Nat.zero_le f,
    fanOK_prune N f L⟩

/-- **front_eq**: a top gate whose cone has only small gates has the same value in the pruned circuit. -/
theorem front_eq (G N f : Nat) : ∀ (L : List LibAccDepGen.Lay) (v : Nat → Nat) (i : Nat), i < G → bndOK G L →
    frontOK G N f L i → upG L v i = upG (pruneL N f L) v i
  | [], _, _, _, _, _ => rfl
  | (R, w, h) :: L, v, i, hi, hb, hfr => by
    show upG L (layG R w h v) i = upG (pruneL N f L) (layG R (pw N f w) h v) i
    rw [front_eq G N f L (layG R w h v) i hi hb.2 hfr.1]
    exact LibAccDepSup.upG_dep G (pruneL N f L) _ _ i hi (bnd_prune G N f L hb.2) (fun j hj => by
      have hjL := depB_prune G N f L i j hj
      have hs := hfr.2 j (LibAccDepSup.depB_lt G i hi L hb.2 j hjL) hjL
      show h j (LibAccDep2Sep.gsum (fun t => w j t * v t) R) =
        h j (LibAccDep2Sep.gsum (fun t => cond (smallB N f w j) (w j t) 0 * v t) R)
      rw [hs]
      rfl)

end LibAccPruneLarge

#print axioms LibAccPruneLarge.pw_ne
#print axioms LibAccPruneLarge.orN_mono
#print axioms LibAccPruneLarge.and_intro
#print axioms LibAccPruneLarge.depB_prune
#print axioms LibAccPruneLarge.bnd_prune
#print axioms LibAccPruneLarge.fanOK_prune
#print axioms LibAccPruneLarge.front_eq
