/-
  lib/acc/AccParBlk.lean — T46 shared library (P vs NP cell 5' round 1743, parallel block functions).
  r disjoint blocks of R input bits (block c is x (R*c), ..., x (R*c+R-1)) and one Boolean function Fs c per block:
  two layers of ACC gates of modulus M ((R+1)^2 <= M) compute all r values at once. The first layer is r parallel copies
  of the pattern layer LibAccBlkFun.L1 (LibAccW5Par.parL), gate 2^R*c+p testing whether block c equals the pattern p
  (lay1); the second layer has one gate per block c that adds the pattern gates of block c with Fs c p = true and tests
  for nonzero (par_fun). This is the assembly step that replaces every small front gate (each reading one free block,
  LibAccFrontLit.front_lit) by wide gates in one go.
    L1P, w2, L2P, lay1, par_fun, par_acc
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlkFun
import lib.acc.AccW5Par

namespace LibAccParBlk
set_option autoImplicit false
open LibMod (md dv)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDepGen (Lay)
open LibAccW5Split (bI)
open LibAccW5SplitG (layG upG)
open LibAccAkOracle (enc dec)
open LibAccBlkFun (cw cnt L1)
open LibAccW5Par (wP parL md_kj dv_kj beq_ne gz blk_sum)

/-- first layer: r parallel copies of the pattern layer, gate 2^R*c+p tests block c against the pattern p. -/
def L1P (R M r : Nat) : Lay := parL r (2 ^ R) R (L1 R M)

/-- second-layer weights: gate c reads the pattern gates of block c with Fs c p = true. -/
def w2 (R : Nat) (Fs : Nat → Nat → Bool) (c q : Nat) : Nat :=
  cond (Nat.beq (dv (2 ^ R) q) c) (bI (Fs c (md (2 ^ R) q))) 0

/-- second layer: gate c is the OR of the chosen pattern gates of block c. -/
def L2P (R r : Nat) (Fs : Nat → Nat → Bool) : Lay :=
  (2 ^ R * r, w2 R Fs, fun _ s => cond (Nat.beq s 0) 0 1)

/-- the first layer: pattern gate p of block b fires exactly when block b of x is p. -/
theorem lay1 (R M r : Nat) (hR : 0 < R) (hM : (R + 1) * (R + 1) ≤ M) (x : Nat → Bool) (b t : Nat)
    (hb : b < r) (ht : t < 2 ^ R) :
    layG (R * r) (wP (2 ^ R) R R (fun p t => cw R (fun t => dec R p t) t))
      (fun i s => bI (Nat.beq (md M s) (cnt R (md (2 ^ R) i)))) (fun t => bI (x t)) (2 ^ R * b + t)
      = bI (Nat.beq t (enc (fun q => x (R * b + q)) R)) := by
  have e : gsum (fun q => wP (2 ^ R) R R (fun p t => cw R (fun t => dec R p t) t) (2 ^ R * b + t) q * bI (x q)) (R * r)
      = gsum (fun q => cw R (fun s => dec R t s) q * bI (x (R * b + q))) R :=
    blk_sum (2 ^ R) R R r (fun p t => cw R (fun t => dec R p t) t) (fun a q => a * bI (x q))
      (fun q => Nat.zero_mul (bI (x q))) hR (Nat.le_refl R) b t hb ht
  show bI (Nat.beq (md M (gsum (fun q => wP (2 ^ R) R R (fun p t => cw R (fun t => dec R p t) t) (2 ^ R * b + t) q
      * bI (x q)) (R * r))) (cnt R (md (2 ^ R) (2 ^ R * b + t)))) = _
  rw [e, md_kj (2 ^ R) b t ht]
  exact LibAccBlkFun.pat_gate R M t hM (fun q => x (R * b + q)) ht

/-- **parallel block functions**: gate c of the second layer outputs Fs c applied to block c of x. -/
theorem par_fun (R M r : Nat) (hR : 0 < R) (hM : (R + 1) * (R + 1) ≤ M) (Fs : Nat → Nat → Bool) (x : Nat → Bool)
    (c : Nat) (hc : c < r) :
    upG [L1P R M r, L2P R r Fs] (fun t => bI (x t)) c = bI (Fs c (enc (fun q => x (R * c + q)) R)) := by
  show cond (Nat.beq (gsum (fun q => w2 R Fs c q * layG (R * r) (wP (2 ^ R) R R (fun p t => cw R (fun t => dec R p t) t))
      (fun i s => bI (Nat.beq (md M s) (cnt R (md (2 ^ R) i)))) (fun t => bI (x t)) q) (2 ^ R * r)) 0) 0 1 = _
  generalize hu : layG (R * r) (wP (2 ^ R) R R (fun p t => cw R (fun t => dec R p t) t))
      (fun i s => bI (Nat.beq (md M s) (cnt R (md (2 ^ R) i)))) (fun t => bI (x t)) = u
  have hU : ∀ b t, b < r → t < 2 ^ R → u (2 ^ R * b + t) = bI (Nat.beq t (enc (fun q => x (R * b + q)) R)) :=
    fun b t hb ht => by rw [← hu]; exact lay1 R M r hR hM x b t hb ht
  rw [LibAccPairColR.gsum_blocks]
  have hz : ∀ b t, t < 2 ^ R → w2 R Fs c (2 ^ R * b + t) * u (2 ^ R * b + t)
      = cond (Nat.beq b c) (bI (Fs c t) * u (2 ^ R * b + t)) 0 := by
    intro b t ht
    show cond (Nat.beq (dv (2 ^ R) (2 ^ R * b + t)) c) (bI (Fs c (md (2 ^ R) (2 ^ R * b + t)))) 0 * u (2 ^ R * b + t) = _
    rw [dv_kj (2 ^ R) b t ht, md_kj (2 ^ R) b t ht]
    cases Nat.beq b c with
    | false => exact Nat.zero_mul _
    | true => rfl
  rw [LibAccPairColR.gsum_single _ c r (fun b _ hbc => by
      show gsum (fun t => w2 R Fs c (2 ^ R * b + t) * u (2 ^ R * b + t)) (2 ^ R) = 0
      rw [gsum_congr _ (fun _ => 0) (2 ^ R) (fun t ht => by rw [hz b t ht, beq_ne hbc]; rfl)]
      exact gz _ (fun _ => rfl) (2 ^ R)) hc]
  generalize he : enc (fun q => x (R * c + q)) R = e
  have heP : e < 2 ^ R := he ▸ LibAccAkOracle.enc_lt (fun q => x (R * c + q)) R
  show cond (Nat.beq (gsum (fun t => w2 R Fs c (2 ^ R * c + t) * u (2 ^ R * c + t)) (2 ^ R)) 0) 0 1 = _
  rw [gsum_congr _ (fun t => bI (Fs c t) * bI (Nat.beq t e)) (2 ^ R) (fun t ht => by
      rw [hz c t ht, LibMod.beq_self c, hU c t hc ht, he]; rfl)]
  rw [LibAccBlkFun.gs_one _ e (2 ^ R) (fun s _ hs => by
      show bI (Fs c s) * bI (Nat.beq s e) = 0
      rw [beq_ne hs]; exact Nat.mul_zero _) heP]
  rw [LibMod.beq_self e]
  cases Fs c e <;> rfl

/-- all gates of both layers are ACC gates of modulus M. -/
theorem par_acc (R M : Nat) :
    (∀ i, LibAccW5SplitG.AccG M (fun s => bI (Nat.beq (md M s) (cnt R (md (2 ^ R) i))))) ∧
    (∀ _ : Nat, LibAccW5SplitG.AccG M (fun s => cond (Nat.beq s 0) 0 1)) :=
  ⟨fun i => (LibAccBlkFun.blk_acc R M).1 (md (2 ^ R) i), (LibAccBlkFun.blk_acc R M).2⟩

end LibAccParBlk

#print axioms LibAccParBlk.lay1
#print axioms LibAccParBlk.par_fun
#print axioms LibAccParBlk.par_acc
