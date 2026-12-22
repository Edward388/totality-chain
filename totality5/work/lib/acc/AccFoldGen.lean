/-
  lib/acc/AccFoldGen.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the
  Beigel–Tarui fold (Lemma 2.8) for layers given by arbitrary gate polynomials, so that the layers of many seeds can be
  put side by side before folding (as in Beigel–Tarui, end of the proof of Lemma 2.5). A layer is (m, j, Q, p): modulus
  m, amplification depth j, gate polynomials Q i in the variables of the layer below, and the point p of the layer below.
  Reads w Ls: the gate values w of the layer above are 0/1 and are read by Q modulo m at p (layer by layer).
    foldG, modsG       the folded polynomial and the moduli m^(2^j) (top first)
    botG               the bottom point
    NormG              2 · norm < m^(2^j) at every step
    foldG_value        evalI r w = nest (modsG Ls) (evalI (foldG Ls r) (botG w Ls))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNatCoef
import lib.acc.AccFoldA

namespace LibAccFoldGen
open LibAccEvalI LibAccBMod LibAccFoldI LibAccSubstI LibAccDepthSeed LibAccGateI LibAccFoldStep

abbrev LayG := Nat × Nat × (Nat → PolI) × (Nat → Int)

def foldG : List LayG → PolI → PolI
  | [], r => r
  | (_, j, Q, _) :: Ls, r => foldG Ls (substI (fun i => ampI j (Q i)) r)

def modsG : List LayG → List Nat
  | [] => []
  | (m, j, _, _) :: Ls => sqNat m j :: modsG Ls

def botG (w : Nat → Int) : List LayG → Nat → Int
  | [] => w
  | (_, _, _, p) :: Ls => botG p Ls

def Reads (w : Nat → Int) : List LayG → Prop
  | [] => True
  | (m, _, Q, p) :: Ls => 0 < m ∧ (∀ i, bmod m (evalI (Q i) p) = w i ∧ (w i = 0 ∨ w i = 1)) ∧ Reads p Ls

def NormG (r : PolI) : List LayG → Prop
  | [] => True
  | (m, j, Q, _) :: Ls => 2 * norm r < sqNat m j ∧ NormG (substI (fun i => ampI j (Q i)) r) Ls

/-- **The generic fold reads the top values.** -/
theorem foldG_value : ∀ (Ls : List LayG) (w : Nat → Int) (r : PolI), Reads w Ls → NormG r Ls →
    evalI r w = nest (modsG Ls) (evalI (foldG Ls r) (botG w Ls))
  | [], _, _, _, _ => rfl
  | (m, j, Q, p) :: Ls, w, r, ⟨hm, hq, hR⟩, ⟨hN, hNs⟩ => by
    have h01 : ∀ i, bmod m (evalI (Q i) p) = 0 ∨ bmod m (evalI (Q i) p) = 1 := fun i => by
      rw [(hq i).1]; exact (hq i).2
    have hs := fold_stepI hm j Q p h01 r hN
    have e : evalI r w = evalI r (fun i => bmod m (evalI (Q i) p)) := evalI_congr (fun i => ((hq i).1).symm) r
    have ih := foldG_value Ls p (substI (fun i => ampI j (Q i)) r) hR hNs
    show evalI r w = bmod (sqNat m j) (nest (modsG Ls) (evalI (foldG Ls (substI (fun i => ampI j (Q i)) r)) (botG p Ls)))
    rw [e, ← hs, ih]

end LibAccFoldGen

#print axioms LibAccFoldGen.foldG_value
