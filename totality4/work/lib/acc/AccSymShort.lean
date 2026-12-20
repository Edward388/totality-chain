/-
  lib/acc/AccSymShort.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, ACC0[p^e] case with short seeds): the
  circuit as one SYM gate over AND gates. The one polynomial of AccMajShort.maj_short, read at a 0/1 input modulo
  Q = p^(2^j), is the number of true AND gates of one list topL (negative monomials repeated Q − 1 times,
  AccTopSym), so the output gate value is majZ #Seeds (bmod Q (#true ANDs of topL at x)) (sym_short), with
  |topL| ≤ Q · norm of the polynomial (len_top).
    topS                       the AND list of the short-seed top polynomial
    sym_short                  output bit = majZ #Seeds (bmod Q (#true ANDs of topS at x))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMajShort

namespace LibAccSymShort
open DetChain LibRing LibPoly LibDist LibInt LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccGoodMajor LibAccTopMajC
  LibAccTopMaj LibAccMultilin LibAccEvalI LibAccGateI LibAccBMod LibAccDepthSeed LibAccDepthBd LibAccFold2
  LibAccTopOne LibAccLayerC LibAccMajSum LibAccTopSum LibAccTopSym LibAccPolAnd LibAccSymSeed LibAccFoldStep
  LibAccMajShort LibAccTopMajS

variable {R : Type} [DecidableEq R] (K : CRing R) (k E : Nat)

/-- the AND list of the short-seed top polynomial. -/
def topS (Gl : GL) (Bd : List (Nat × Nat)) (w j : Nat) (els : List R) (t : Nat) : List (List Nat) :=
  symL (sumP (ampL j (polsL k (fun σs => (foldB2 (layT Gl (toVec K k E Gl σs)) Bd 1 1 (varI w)).1)
    (tupL (tupL (prodL els els) t) Gl.length)))) (sqNat (k + 1) j - 1)

/-- **The circuit as one SYM gate over AND gates.** -/
theorem sym_short (hk1 : 1 ≤ k) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K)
    (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a)
    (n : Nat) (x : Nat → Bool) (Gl : GL) (hAK : AllK k Gl) (hS : StatOK Gl) (W Gm Fw : Nat) (hL : LayOK k W Gm Gl)
    (els : List R) (hd : Dist els) (t : Nat) (hFw : W * els.length + els.length * (k + 1) ^ e ≤ Fw + els.length)
    (hmaj : 2 * Gl.length * (Gm * Fw ^ t) < sumS (fun _ => 1) (tupL (prodL els els) t))
    (Bd : List (Nat × Nat)) (hB : ∀ σs, BdOK (layT Gl (toVec K k (e + 1) Gl σs)) Bd) (w j : Nat)
    (hQ : 2 * lenS (tupL (tupL (prodL els els) t) Gl.length) ≤ sqNat (k + 1) j) :
    majZ (lenS (tupL (tupL (prodL els els) t) Gl.length))
      (bmod (sqNat (k + 1) j) (Int.ofNat (cntA (nthB (varL n x)) (topS K k (e + 1) Gl Bd w j els t)))) =
      nthB (valsG (varL n x) Gl) w := by
  have hm := maj_short K k hk1 hp hc hK h10 k' hk e hF n x Gl hAK hS W Gm Fw hL els hd t hFw hmaj Bd hB w j hQ
  have hs := bmod_sym (sqNat (k + 1) j) (sqNat_pos (Nat.zero_lt_succ k) j) (nthB (varL n x))
    (sumP (ampL j (polsL k (fun σs => (foldB2 (layT Gl (toVec K k (e + 1) Gl σs)) Bd 1 1 (varI w)).1)
      (tupL (tupL (prodL els els) t) Gl.length))))
  rw [← evalI_congr (emb_bI n x)] at hs
  unfold topS
  rw [← hs]
  exact hm

end LibAccSymShort

#print axioms LibAccSymShort.sym_short
