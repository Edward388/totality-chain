/-
  lib/acc/AccTopSym.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, ACC0[p^e] case): the top majority
  under one modulus Q = m^(2^j) (AccTopSum) as one SYM gate over AND gates. The summed amplified polynomial at a 0/1
  input is replaced, modulo Q, by one count of true AND gates over symL (Q − 1) (negative monomials repeated Q − 1
  times, AccSymSeed), so the circuit output is majZ S (bmod Q (#true ANDs)), a symmetric function of that count.
    bmod_sym              bmod Q (evalI P (0/1 point)) = bmod Q (#true ANDs of symL P (Q − 1))
    topL                  the AND list of the top polynomial Σ_s ampI j P_s
    top_sym               more than half right  ⇒  majZ S (bmod Q (#true ANDs of topL at x)) = f
    len_top               |topL| ≤ Q · norm (Σ_s ampI j P_s)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTopSum
import lib.acc.AccSymSeed

namespace LibAccTopSym
open LibInt LibAccMultilin LibAccEsymB LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccSubstI LibAccTopMaj
  LibAccMajSum LibAccFoldI LibAccTopSum LibAccPolAnd LibAccSymSeed LibAccDepthSeed LibAccFoldStep LibAccLayerC

/-- **One modulus, one count.** -/
theorem bmod_sym (Q : Nat) (hQ : 0 < Q) (b : Nat → Bool) (P : List (Int × List Nat)) :
    bmod Q (evalI P (fun i => bI (b i))) = bmod Q (Int.ofNat (cntA b (symL P (Q - 1)))) :=
  nest_sym Q [] hQ b P

/-- the AND list of the top polynomial. -/
def topL (m j : Nat) (Ps : List PolI) : List (List Nat) := symL (sumP (ampL j Ps)) (sqNat m j - 1)

/-- **The top majority as one SYM gate over AND gates.** -/
theorem top_sym {m : Nat} (hm : 0 < m) (j n : Nat) (x : Nat → Bool) (Ps : List PolI) (os : List Bool)
    (hb : MatchB m (emb n x) Ps os) (hS : 2 * lenB os ≤ sqNat m j) (f : Bool) (h : lenB os < 2 * agree f os) :
    majZ (lenB os) (bmod (sqNat m j) (Int.ofNat (cntA (nthB (varL n x)) (topL m j Ps)))) = f := by
  have e := bmod_sym (sqNat m j) (sqNat_pos hm j) (nthB (varL n x)) (sumP (ampL j Ps))
  rw [← evalI_congr (emb_bI n x) (sumP (ampL j Ps))] at e
  unfold topL
  rw [← e]
  exact top_sum hm j (emb n x) Ps os hb hS f h

/-- **Size of the SYM∘AND list.** -/
theorem len_top {m : Nat} (hm : 0 < m) (j : Nat) (Ps : List PolI) :
    lenL (topL m j Ps) ≤ sqNat m j * norm (sumP (ampL j Ps)) := by
  have h := len_sym (sumP (ampL j Ps)) (sqNat m j - 1)
  have e : sqNat m j - 1 + 1 = sqNat m j :=
    match Nat.le.dest (sqNat_pos hm j) with
    | ⟨d, hd⟩ => by
      have h1 : sqNat m j = d + 1 := by rw [← hd]; lib_nat
      rw [h1, sub_cancel d 1]
  rw [e] at h
  exact h

end LibAccTopSym

#print axioms LibAccTopSym.bmod_sym
#print axioms LibAccTopSym.top_sym
#print axioms LibAccTopSym.len_top
