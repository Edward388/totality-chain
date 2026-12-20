/-
  lib/acc/AccLayerSeed.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B2): one seed for a whole layer.
  A layer is a list of OR/AND gates, each reading n wires (fan-in made uniform by repeating a wire, which keeps OR and
  AND). For a fixed 0/1 input b, if the layer has fewer than p^t gates, there is a tuple of t vectors in [0,p)^n at which
  every gate's Razborov–Smolensky polynomial has residue exactly the gate value.
    Gate             (true, ys) = OR of the wires ys, (false, ys) = AND
    gPol, gVal, gBad polynomial, value and bad-seed indicator of a gate
    badL_rare        the bad indicators of a layer are AllRare
    layer_good       anyI (badL …) s = 0  ⇒  GoodAll (every gate exact at s)
    layer_seed       |gs| < p^t  ⇒  ∃ s, TupB p n t s ∧ GoodAll
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedMatch

namespace LibAccLayerSeed
open LibMod LibInt LibZp LibAccMultilin LibAccBMod LibAccEvalI LibAccGateI LibAccRSCount LibAccRSRounds LibAccOrRS
  LibAccAndRS LibAccUnion LibAccRSFail LibAccGoodSeed LibAccSeedMatch

abbrev Gate := Bool × List Nat

def gPol (k : Nat) (g : Gate) (s : List (List Nat)) : List (Int × List Nat) :=
  match g.1 with
  | true => orRS k g.2 s
  | false => andRS k g.2 s

def gVal (b : Nat → Bool) (g : Gate) : Bool :=
  match g.1 with
  | true => anyT (lB b g.2)
  | false => andT (lB b g.2)

def gBad (p : Nat) (b : Nat → Bool) (g : Gate) (s : List (List Nat)) : Nat :=
  match g.1 with
  | true => orBad p (lB b g.2) s
  | false => andBad p b g.2 s

def badL (p : Nat) (b : Nat → Bool) : List Gate → List (List (List Nat) → Nat)
  | [] => []
  | g :: gs => gBad p b g :: badL p b gs

theorem len_badL (p : Nat) (b : Nat → Bool) : ∀ gs : List Gate, (badL p b gs).length = gs.length
  | [] => rfl
  | _ :: gs => by show (badL p b gs).length + 1 = gs.length + 1; rw [len_badL p b gs]

/-- every gate reads n wires. -/
def LenAll (n : Nat) : List Gate → Prop
  | [] => True
  | g :: gs => g.2.length = n ∧ LenAll n gs

theorem gBad_rare {p : Nat} (hp : 0 < p) (b : Nat → Bool) (n t : Nat) (g : Gate) (hn : g.2.length = n) :
    p ^ t * cntT p n t (gBad p b g) ≤ p ^ (n * t) := by
  match g with
  | (true, ys) =>
    have h := orBad_rare hp (lB b ys) t
    rw [len_lB] at h
    have hn' : ys.length = n := hn
    rw [hn'] at h
    exact h
  | (false, ys) =>
    have h := andBad_rare hp b ys t
    have hn' : ys.length = n := hn
    rw [hn'] at h
    exact h

theorem badL_rare {p : Nat} (hp : 0 < p) (b : Nat → Bool) (n t : Nat) :
    ∀ gs, LenAll n gs → AllRare p n t (badL p b gs)
  | [], _ => trivial
  | g :: gs, ⟨h1, h2⟩ => ⟨gBad_rare hp b n t g h1, badL_rare hp b n t gs h2⟩

/-- every gate's polynomial has the exact gate value at the seed. -/
def GoodAll (k : Nat) (b : Nat → Bool) (s : List (List Nat)) : List Gate → Prop
  | [] => True
  | g :: gs => bmod (k + 1) (evalI (gPol k g s) (vB b)) = bInt (gVal b g) ∧ GoodAll k b s gs

section
variable {k : Nat} (hk : 1 ≤ k) (hp : Prime1 k)

include hk hp in
theorem gate_good (b : Nat → Bool) (s : List (List Nat)) (g : Gate) (h : gBad (k + 1) b g s = 0) :
    bmod (k + 1) (evalI (gPol k g s) (vB b)) = bInt (gVal b g) := by
  match g with
  | (true, ys) => exact or_good hk hp ys s b h
  | (false, ys) => exact and_good hk hp ys s b h

include hk hp in
theorem layer_good (b : Nat → Bool) (s : List (List Nat)) :
    ∀ gs, anyI (badL (k + 1) b gs) s = 0 → GoodAll k b s gs
  | [], _ => trivial
  | g :: gs, h =>
    match anyI_zero _ _ s h with
    | ⟨h1, h2⟩ => ⟨gate_good hk hp b s g h1, layer_good b s gs h2⟩

include hk hp in
/-- **One seed for the whole layer.** -/
theorem layer_seed (b : Nat → Bool) (n t : Nat) (gs : List Gate) (hn : LenAll n gs) (hG : gs.length < (k + 1) ^ t) :
    ∃ s, TupB (k + 1) n t s ∧ GoodAll k b s gs := by
  have hG' : (badL (k + 1) b gs).length < (k + 1) ^ t := by rw [len_badL]; exact hG
  match good_seed (Nat.succ_pos k) n t _ (badL_rare (Nat.succ_pos k) b n t gs hn) hG' with
  | ⟨s, hs, h0⟩ => exact ⟨s, hs, layer_good hk hp b s gs h0⟩

end

end LibAccLayerSeed

#print axioms LibAccLayerSeed.len_badL
#print axioms LibAccLayerSeed.gBad_rare
#print axioms LibAccLayerSeed.badL_rare
#print axioms LibAccLayerSeed.gate_good
#print axioms LibAccLayerSeed.layer_good
#print axioms LibAccLayerSeed.layer_seed
