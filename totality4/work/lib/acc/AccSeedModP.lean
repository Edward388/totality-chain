/-
  lib/acc/AccSeedModP.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, ACC0[p^e] case): the bit of a seed
  modulo the one prime p. When every layer works modulo the same prime p = k + 1 (OneP), every modulus of the folded
  reading foldB2 is a power of p (fold_allMul), and a nested reading over multiples of p agrees with y modulo p
  (nest_modp). So a seed whose nested reading is the bit o has bmod p (y^k) = o (good_bit, with AccSeedBit), while
  every other seed still gives some bit (bit_pow): the hypotheses of the top sum (AccTopSum.MatchB) for P_σ^k.
    AllMul, nest_modp       moduli all multiples of m  ⇒  bmod m (nest Ms y) = bmod m y
    sqNat_mul               m^(2^j) = m · c
    OneP, fold_allMul       one prime in every layer  ⇒  every modulus of foldB2 is a multiple of p
    good_bit                nest (foldB2 …).2 y = o  ⇒  bmod p (y^k) = o
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedBit
import lib.acc.AccFold2

namespace LibAccSeedModP
open LibInt LibAccMultilin LibAccSubstI LibAccEvalI LibAccBMod LibAccGateI LibAccTopMaj LibAccSeedBit LibAccDepthSeed LibAccFold2 LibAccTopSum
  LibAccFoldStep

/-- every modulus is a positive multiple of m. -/
def AllMul (m : Nat) : List Nat → Prop
  | [] => True
  | M :: Ms => (∃ c, M = m * c) ∧ 0 < M ∧ AllMul m Ms

theorem nest_modp {m : Nat} (hm : 0 < m) : ∀ Ms : List Nat, AllMul m Ms → ∀ y : Int, bmod m (nest Ms y) = bmod m y
  | [], _, _ => rfl
  | M :: Ms, ⟨⟨c, hc⟩, hM, h⟩, y => by
    show bmod m (bmod M (nest Ms y)) = bmod m y
    rw [hc] at hM ⊢
    rw [bmod_bmod hm hM, nest_modp hm Ms h y]

theorem sqNat_mul (m : Nat) : ∀ j, ∃ c, sqNat m j = m * c
  | 0 => ⟨1, (Nat.mul_one m).symm⟩
  | j + 1 =>
    match sqNat_mul m j with
    | ⟨c, hc⟩ => ⟨c * (m * c), by
        show sqNat m j * sqNat m j = m * (c * (m * c))
        rw [hc]; lib_nat⟩

/-- every layer works modulo the same prime k + 1. -/
def OneP (k : Nat) : List Lay → Prop
  | [] => True
  | (_, k', _) :: T => k' = k ∧ OneP k T

theorem fold_allMul (k : Nat) : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat) (r : PolI),
    OneP k T → AllMul (k + 1) (foldB2 T Bd D N r).2
  | [], _, _, _, _, _ => trivial
  | (gs, k', s) :: T, Bd, D, N, r, ⟨hk, hT⟩ => by
    subst hk
    exact ⟨sqNat_mul (k' + 1) _, sqNat_pos (Nat.zero_lt_succ k') _, fold_allMul k' T _ _ _ _ hT⟩

/-- **A good seed's bit modulo the one prime.** -/
theorem good_bit {k : Nat} (hk : 1 ≤ k) (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat) (r : PolI)
    (hT : OneP k T) (y : Int) (o : Bool) (h : nest (foldB2 T Bd D N r).2 y = bInt o) :
    bmod (k + 1) (powZ y k) = bInt o := by
  have hm : 0 < k + 1 := Nat.zero_lt_succ k
  have h1 := nest_modp hm _ (fold_allMul k T Bd D N r hT) y
  rw [h] at h1
  have h2 : bmod (k + 1) (bInt o) = bInt o := by
    cases o with
    | false => exact bmod_ofNat hm (Nat.zero_le _)
    | true => exact bmod_ofNat hm (Nat.succ_le_succ hk)
  rw [h2] at h1
  exact bit_keep hk y o h1.symm

end LibAccSeedModP

#print axioms LibAccSeedModP.nest_modp
#print axioms LibAccSeedModP.sqNat_mul
#print axioms LibAccSeedModP.fold_allMul
#print axioms LibAccSeedModP.good_bit
