/-
  lib/acc/AccSepLX.lean — T46 shared library, P vs NP cell 5' (round 1049, depth-d separation on a subcube, OR).
  The bottom layer (ab, hb) is a layer over the input vector (gsum_ind, lay_bv); restricting the inputs to a set P
  (others 0) is the circuit with bottom weights ab t (selF P n i) on |P| inputs (AccDep2Sub.sw_emb), and OR stays an
  OR-type target there (AccSep3DX.or_sepX). So AccSepL.sepL gives sepLX: a depth-(|L|+1) MOD_6 circuit computing
  OR_n whose restriction to P satisfies NGood cannot have |P| >= 10 F + 1.
    gsum_ind, lay_bv, sepLX
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSepL
import lib.acc.AccSep3DX
namespace LibAccSepLX
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS selF)
open LibAccDep2Sub (emb sw_emb)
open LibAccDep3Red (bv)
open LibAccDepGen (lay up up_congr)
open LibAccLayAff (SLay lays cnt0)
open LibAccSepL (FB NGood sepL)

theorem gsum_ind (n : Nat) (a : Nat → Nat) (x : Nat → Bool) :
    ∀ k, gsum (fun s => a s * cond (x s) 1 0) k = sw a x k
  | 0 => rfl
  | k + 1 => by
    show gsum (fun s => a s * cond (x s) 1 0) k + a k * cond (x k) 1 0 = sw a x k + cond (x k) (a k) 0
    rw [gsum_ind n a x k]
    cases x k
    · show _ + a k * 0 = _ + 0; rw [Nat.mul_zero]
    · show _ + a k * 1 = _ + a k; rw [Nat.mul_one]

/-- the bottom layer read as a layer over the input vector. -/
theorem lay_bv (n : Nat) (ab hb : Nat → Nat → Nat) (x : Nat → Bool) (t : Nat) :
    lay n ab hb (fun s => cond (x s) 1 0) t = bv n ab hb t x := by
  show hb t (md 6 (gsum (fun s => ab t s * cond (x s) 1 0) n)) = hb t (md 6 (sw (ab t) x n))
  rw [gsum_ind n (ab t) x n]

/-- **Separation at any depth on an input set P, target OR.** Bottom layer (ab, hb) with separated set S1, upper
    layers L, MOD_6 top over r values: if, on the subcube P (other inputs 0), the restricted circuit satisfies the
    structural condition NGood and |P| >= 10 F + 1, it does not compute OR_n. -/
theorem sepLX (n r : Nat) (ab hb : Nat → Nat → Nat) (S1 : Nat → Bool) (L : List SLay) (T : Nat → Bool)
    (P : Nat → Bool)
    (hN : NGood (cntS P n) r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) (fun _ => 0)
      LibAccDep2OrW.eb)
    (hn : 10 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) + 1 ≤ cntS P n)
    (hc : ∀ x, T (md 6 (gsum (up (lays L) (fun t => bv n ab hb t x)) r)) = LibAccDavCover.anyT x n) : False := by
  refine sepL (cntS P n) r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) T
    (fun y => LibAccDavCover.anyT (emb P y) n) (Nat.le_refl _) hN hn
    (fun y hy => LibAccSep3DX.or_sepX P n y hy) (fun y => ?_)
  show T (md 6 (gsum (up (lays L) (lay (cntS P n) (fun t i => ab t (selF P n i)) hb (fun s => cond (y s) 1 0))) r)) = _
  have hv : ∀ t, lay (cntS P n) (fun t i => ab t (selF P n i)) hb (fun s => cond (y s) 1 0) t = bv n ab hb t (emb P y) :=
    fun t => by
      rw [lay_bv]
      show hb t (md 6 (sw (fun i => ab t (selF P n i)) y (cntS P n))) = hb t (md 6 (sw (ab t) (emb P y) n))
      rw [sw_emb P (ab t) y n]
  rw [gsum_congr _ _ r (fun i _ => up_congr (lays L) _ _ hv i)]
  exact hc (emb P y)

end LibAccSepLX

#print axioms LibAccSepLX.gsum_ind
#print axioms LibAccSepLX.lay_bv
#print axioms LibAccSepLX.sepLX
