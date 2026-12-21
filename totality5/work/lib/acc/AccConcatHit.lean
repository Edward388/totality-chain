/-
  lib/acc/AccConcatHit.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha): the hitting-set
  theorem for the explicit binary concatenated design. Sets: setC (k m) (t+1) p for the coefficient lists p of length
  kk over F_p (p = k m + 1 prime, p ≤ 2^(t+1)); set size q = p·2^(t+1), seed length r = 2q, output length M = p^kk,
  common positions < a = 2^t·(p + kk). If f on q bits has no AF formula of size ≤ |D| + 1 + leaves(D)·5·2^(a−1) + 1
  agreeing on a counted majority (multiplied form), every AF test D on M bits accepting more than M·d/2^r of the words
  accepts the generator output at some seed of r bits.
    ntL_mpN, desC, len_desC, sj_desC     the design list
    concat_hit                           the theorem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccConcatAgr

namespace LibAccConcatHit
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccPrgNextBit LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb
open LibAccNWGen LibAccNWPiece LibAccNWPolys LibAccNWDesSeed LibAccNWDesThm LibAccNWHitDes LibAccConcatPos LibAccConcatAgr
open LibEulerCrit LibZp LibFFInst

theorem ntL_mpN (g : List Nat → List Nat) : ∀ (L : List (List Nat)) (j : Nat), j < L.length → ntL (mpN g L) j = g (ntL L j)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: L, j + 1, h => ntL_mpN g L j (Nat.lt_of_succ_lt_succ h)

variable (m t kk : Nat)

/-- the binary concatenated design. -/
def desC : List (List Nat) := mpN (setC (k m) (t + 1)) (polys (k m + 1) kk)

theorem len_desC : (desC m t kk).length = (k m + 1) ^ kk := by
  unfold desC; rw [len_mpN, len_polys]

theorem sj_desC (j : Nat) (hj : j < (k m + 1) ^ kk) : Sj (desC m t kk) j = setC (k m) (t + 1) (pp (k m) kk j) :=
  ntL_mpN _ _ j ((len_polys (k m + 1) kk).symm ▸ hj)

/-- **The concatenated generator hits every dense small AF test when f is hard.** -/
theorem concat_hit (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1)) (d : Nat) (f : List Bool → Bool) (D : AF)
    (hd : (k m + 1) ^ kk * d < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * cntT (fun L => evA (asgB L) D) (cube ((k m + 1) ^ kk)))
    (hH : ∀ F : AF, szA F ≤ szA D + 1 + lvA D * (5 * 2 ^ (2 ^ t * (k m + 1 + kk) - 1)) + 1 →
      2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ ((k m + 1) ^ kk) * 2 *
          cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube ((k m + 1) * 2 ^ (t + 1))) ≤
        2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ ((k m + 1) ^ kk) + 2 * d)) :
    ∃ s, s ∈ cube (2 * ((k m + 1) * 2 ^ (t + 1))) ∧ evA (asgB (nwD f (desC m t kk) s)) D = true := by
  have hlen := len_desC m t kk
  have hS : ∀ j, j < (desC m t kk).length → (Sj (desC m t kk) j).length = (k m + 1) * 2 ^ (t + 1) ∧
      Nd (Sj (desC m t kk) j) ∧ ∀ s, s ∈ Sj (desC m t kk) j → s < 2 * ((k m + 1) * 2 ^ (t + 1)) := by
    intro j hj
    rw [hlen] at hj
    rw [sj_desC m t kk j hj]
    exact ⟨len_setC _ _ _, nd_setC _ _ _, lt_setC _ _ _⟩
  have hI : ∀ j i, j < i → i < (desC m t kk).length →
      (agrD (Sj (desC m t kk) i) (Sj (desC m t kk) j)).length + 1 ≤ 2 ^ t * (k m + 1 + kk) := by
    intro j i hji hi
    rw [hlen] at hi
    rw [sj_desC m t kk i hi, sj_desC m t kk j (Nat.lt_trans hji hi)]
    have fi := pp_facts (k m) kk i hi
    have fj := pp_facts (k m) kk j (Nat.lt_trans hji hi)
    exact concat_agr t m hp kk hT _ _ fi.1 fj.1 fi.2 fj.2 (pp_ne (k m) kk j i hji hi)
  rw [hlen] at hS hI
  have hd' : (desC m t kk).length * d < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) *
      cntT (fun L => evA (asgB L) D) (cube (desC m t kk).length) := by rw [hlen]; exact hd
  have hH' : ∀ F : AF, szA F ≤ szA D + 1 + lvA D * (5 * 2 ^ (2 ^ t * (k m + 1 + kk) - 1)) + 1 →
      2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ (desC m t kk).length * 2 *
          cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube ((k m + 1) * 2 ^ (t + 1))) ≤
        2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ (desC m t kk).length + 2 * d) := by
    rw [hlen]; exact hH
  exact nw_hit_des f (desC m t kk) _ _ _ d D (fun j hj => hS j (hlen ▸ hj)) (fun j i hji hi => hI j i hji (hlen ▸ hi)) hd' hH'

end LibAccConcatHit

#print axioms LibAccConcatHit.ntL_mpN
#print axioms LibAccConcatHit.len_desC
#print axioms LibAccConcatHit.sj_desC
#print axioms LibAccConcatHit.concat_hit
