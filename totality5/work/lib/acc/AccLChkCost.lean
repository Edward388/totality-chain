/-
  lib/acc/AccLChkCost.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: step count of the checker's
  agreement loop. agrHC fC gC s N runs the instrumented functions fC, gC (value, steps) on s, …, s+N−1; its value is
  agrH of the values (agrHC_fst) and its steps are at most N·(B + C + 1) when every fC step count is at most B and
  every gC step count is at most C (agrHC_snd). With fC = bitGC F t z (AccBitCost) the agreement of the encoded
  witness with any instrumented point evaluation gC of G over 2^q positions costs at most
  2^q·(2|F| + 2|z| + blockCost t + C + 1) (agr_cost).
    agrHC, agrHC_fst, agrHC_snd, agr_cost
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLChk

namespace LibAccLChkCost
open LibAccJohnson1 LibAccLChk LibAccBitCost LibAccBitG LibAccFieldTable LibKumTower

def agrHC (fC gC : Nat → Bool × Nat) : Nat → Nat → Nat × Nat
  | _, 0 => (0, 0)
  | s, N + 1 => (eqb (fC s).1 (gC s).1 + (agrHC fC gC (s + 1) N).1, (fC s).2 + (gC s).2 + 1 + (agrHC fC gC (s + 1) N).2)

theorem agrHC_fst (fC gC : Nat → Bool × Nat) : ∀ (N s : Nat),
    (agrHC fC gC s N).1 = agrH (fun i => (fC i).1) (fun i => (gC i).1) s N
  | 0, _ => rfl
  | N + 1, s => by
    show eqb (fC s).1 (gC s).1 + (agrHC fC gC (s + 1) N).1 =
      eqb (fC s).1 (gC s).1 + agrH (fun i => (fC i).1) (fun i => (gC i).1) (s + 1) N
    rw [agrHC_fst fC gC N (s + 1)]

theorem agrHC_snd (fC gC : Nat → Bool × Nat) (B C : Nat) (hf : ∀ i, (fC i).2 ≤ B) (hg : ∀ i, (gC i).2 ≤ C) :
    ∀ (N s : Nat), (agrHC fC gC s N).2 ≤ N * (B + C + 1)
  | 0, _ => Nat.le_of_eq (Nat.zero_mul _).symm
  | N + 1, s => by
    show (fC s).2 + (gC s).2 + 1 + (agrHC fC gC (s + 1) N).2 ≤ (N + 1) * (B + C + 1)
    have e : (N + 1) * (B + C + 1) = (B + C + 1) + N * (B + C + 1) := by
      generalize B + C + 1 = X; lib_nat
    rw [e]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (hf s) (hg s)) 1) (agrHC_snd fC gC B C hf hg N (s + 1))

section
variable {R : Type} (F : FFData R)

/-- **Cost of the agreement loop with the bit function.** -/
theorem agr_cost (t q : Nat) (z : List Bool) (gC : Nat → Bool × Nat) (C : Nat) (hg : ∀ i, (gC i).2 ≤ C) :
    (agrHC (bitGC F t z) gC 0 (2 ^ q)).1 = agrH (bitG F t z) (fun i => (gC i).1) 0 (2 ^ q) ∧
    (agrHC (bitGC F t z) gC 0 (2 ^ q)).2 ≤
      2 ^ q * ((F.els.length + 2 * z.length + F.els.length + blockCost t) + C + 1) := by
  refine ⟨?_, agrHC_snd _ gC _ C (fun i => bitGC_snd F t z i) hg (2 ^ q) 0⟩
  rw [agrHC_fst]
  exact agrH_congr _ _ _ _ (2 ^ q) 0 (fun i _ => bitGC_fst F t z i) (fun _ _ => rfl)

end

end LibAccLChkCost

#print axioms LibAccLChkCost.agrHC_fst
#print axioms LibAccLChkCost.agrHC_snd
#print axioms LibAccLChkCost.agr_cost
