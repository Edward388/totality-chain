/-
  lib/acc/AccW5.lean — T46 shared library, P vs NP cell 5' (wall W5 of work/PNP_MAG.md): the Nechiporuk measure of a
  language with a local oracle formula is small. For any oracle O and oracle formula g (AccMagLocal.OF) computing F,
  and any block inB,
    w5_block   a list of outside assignments with pairwise different subfunctions of F on the block has length at most
               2^(lenD inB g)  (AccMagNechOracle.nech_count + pigeonhole)
    w5_and     for an AND of oracle gates of fan-in ℓ (the shape of AccMcspGapLocal.gap_local) the bound is
               2^(ℓ·(oracle gates touching the block) + 1)
  Summed over blocks this gives Nechiporuk measure ≤ Σ_B (ℓ·t_B + 1) ≤ ℓ²·t + #blocks: every language that magnification
  applies to through a local oracle formula has Nechiporuk measure below the magnification threshold, so Nechiporuk-type
  counting (AccNechCount, AccNechED, AccSig3Bin) cannot prove GoodW.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNatProof
import lib.acc.AccMagNechOracle

namespace LibAccW5
open Found.Pnp815 LibAccMagLocal LibAccMagNechOracle LibAccNechSep

def SubO (inB : Nat → Bool) (F : (Nat → Bool) → Bool) (z1 z2 : Nat → Bool) : Prop :=
  ∃ y, F (mix inB y z1) ≠ F (mix inB y z2)

/-- **W5 per block.** -/
theorem w5_block (inB : Nat → Bool) (O : List Bool → Bool) (g : OF) (F : (Nat → Bool) → Bool)
    (hF : ∀ x, evO O x g = F x) (Zs : List (Nat → Bool)) (hp : PW (SubO inB F) Zs) :
    Zs.length ≤ 2 ^ lenD inB g :=
  LibAccNechCeil.key_pigeon (SubO inB F) (fun z => desc inB O z g) (lenD inB g) (fun z => len_desc inB O z g)
    (fun a b ⟨y, hy⟩ e => hy (by rw [← hF, ← hF]; exact desc_det inB O a b g e y)) Zs hp

/-- **W5 for an AND of oracle gates of fan-in ℓ.** -/
theorem w5_and (inB : Nat → Bool) (O : List Bool → Bool) (ℓ : Nat) (l : OFL) (h : AndOrc ℓ l)
    (F : (Nat → Bool) → Bool) (hF : ∀ x, evO O x (OF.andG l) = F x) (Zs : List (Nat → Bool))
    (hp : PW (SubO inB F) Zs) : Zs.length ≤ 2 ^ (ℓ * nDep inB l + 1) :=
  Nat.le_trans (w5_block inB O (OF.andG l) F hF Zs hp)
    (match Nat.le.dest (nech_and_orc inB ℓ l h) with
     | ⟨d, hd⟩ => by rw [← hd]; exact LibAccNechCount.pow_mono 1 _ d)

end LibAccW5

#print axioms LibAccW5.w5_block
#print axioms LibAccW5.w5_and
