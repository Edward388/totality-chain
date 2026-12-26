import lib.acc.AccDep3Bot
import lib.acc.AccMixWire
/-
  lib/acc/AccDep3Red.lean — T46 shared library, P vs NP cell 5' (round 392, wall W60/depth 3: reduction to depth 2).
  Depth-3 circuits of MOD_6 gates: bottom gates hb t (a_t · x mod 6), middle gates hm i (sum_t wm i t · bottom_t mod 6),
  top T (sum_i middle_i mod 6). Under a block substitution where every bottom gate reads at most one block (kt t) and
  every block has size ≡ 1 mod q, the circuit becomes the explicit depth-2 circuit Gz on the K new variables
  computing MOD_q (red_circ), so its z-wires obey the n log n bound (red_modq).
    gsum_congr_eq, mid_val, red_circ, red_modq
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3Red
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum)
open LibAccHashAvg (cX)
open LibAccBlockSub (sub colsum md_sub_congr)
open LibAccMidRed (mid_red)
open LibAccDep3Bot (bot_val)
open LibAccAOKill (LG)
open LibAccMixSub (lv supp)

def bv (n : Nat) (ab : Nat → Nat → Nat) (hb : Nat → Nat → Nat) (t : Nat) (x : Nat → Bool) : Nat :=
  hb t (md 6 (sw (ab t) x n))

def mv (n R : Nat) (ab hb wm hm : Nat → Nat → Nat) (i : Nat) (x : Nat → Bool) : Nat :=
  hm i (md 6 (gsum (fun t => wm i t * bv n ab hb t x) R))

def ut (n : Nat) (ab hb : Nat → Nat → Nat) (bl kt : Nat → Nat) (t : Nat) : Nat := hb t (md 6 (colsum (ab t) bl n (kt t)))
def vt (hb : Nat → Nat → Nat) (t : Nat) : Nat := hb t (md 6 0)

def Cc (R : Nat) (hb wm : Nat → Nat → Nat) (i : Nat) : Nat := gsum (fun t => wm i t * vt hb t) R

def Wz (n R : Nat) (ab hb wm : Nat → Nat → Nat) (bl kt : Nat → Nat) (i : Nat) : Nat → Nat :=
  colsum (fun t => wm i t * (ut n ab hb bl kt t + 5 * vt hb t)) (fun t => kt t + 1) R

def Gz (n R : Nat) (ab hb wm hm : Nat → Nat → Nat) (bl kt : Nat → Nat) (i : Nat) : LG :=
  .md (Wz n R ab hb wm bl kt i) (fun y => hm i (md 6 (Cc R hb wm i + y)))

theorem gsum_congr_eq (f g : Nat → Nat) : ∀ R, (∀ t, t < R → f t = g t) → gsum f R = gsum g R :=
  LibAccDep2Sep.gsum_congr f g

/-- **Each middle gate becomes a MOD_6 gate on the new variables.** -/
theorem mid_val (n R K : Nat) (ab hb wm hm : Nat → Nat → Nat) (bl kt : Nat → Nat) (hK : ∀ j, j < n → bl j ≤ K)
    (hkt : ∀ t, t < R → kt t < K) (h0 : ∀ t, t < R → ∀ k, k < K → k ≠ kt t → md 6 (colsum (ab t) bl n k) = 0)
    (i : Nat) (z : Nat → Bool) :
    mv n R ab hb wm hm i (sub bl z) = lv K (Gz n R ab hb wm hm bl kt i) z := by
  show hm i (md 6 (gsum (fun t => wm i t * bv n ab hb t (sub bl z)) R))
    = hm i (md 6 (Cc R hb wm i + md 6 (sw (Wz n R ab hb wm bl kt i) z K)))
  rw [gsum_congr_eq _ (fun t => wm i t * cond (z (kt t)) (ut n ab hb bl kt t) (vt hb t)) R
      (fun t ht => by
        show wm i t * hb t (md 6 (sw (ab t) (sub bl z) n)) = _
        rw [bot_val (ab t) (hb t) bl n K (kt t) hK (hkt t ht) (h0 t ht) z]
        rfl),
    mid_red (wm i) (ut n ab hb bl kt) (vt hb) kt z R K hkt, md_add_r (by decide : 0 < 6)]
  rfl

/-- **Reduction: the substituted depth-3 circuit is a depth-2 circuit computing MOD_q.** -/
theorem red_circ (Q n R r K : Nat) (ab hb wm hm : Nat → Nat → Nat) (T : Nat → Bool) (bl kt : Nat → Nat)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (hK : ∀ j, j < n → bl j ≤ K) (hkt : ∀ t, t < R → kt t < K)
    (h0 : ∀ t, t < R → ∀ k, k < K → k ≠ kt t → md 6 (colsum (ab t) bl n k) = 0)
    (h1 : ∀ k, k < K → md (Q + 1) (colsum (fun _ => 1) bl n k) = md (Q + 1) 1) :
    ∀ z, T (md 6 (gsum (fun i => lv K (Gz n R ab hb wm hm bl kt i) z) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) z K)) 0 := by
  intro z
  rw [← gsum_congr_eq _ _ r (fun i _ => mid_val n R K ab hb wm hm bl kt hK hkt h0 i z), hc (sub bl z),
    md_sub_congr (Q + 1) (Nat.succ_pos Q) bl n K hK h1 z]

/-- **Depth-3 bound through the reduction:** the z-wires of the reduced circuit satisfy the n log n bound in K. -/
theorem red_modq (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r m : Nat) (ab hb wm hm : Nat → Nat → Nat) (T : Nat → Bool)
    (bl kt : Nat → Nat) (J : Nat) (hJ : 8 * (12 + 2 * Q) * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (hK : ∀ j, j < n → bl j ≤ m + 1) (hkt : ∀ t, t < R → kt t < m + 1)
    (h0 : ∀ t, t < R → ∀ k, k < m + 1 → k ≠ kt t → md 6 (colsum (ab t) bl n k) = 0)
    (h1 : ∀ k, k < m + 1 → md (Q + 1) (colsum (fun _ => 1) bl n k) = md (Q + 1) 1) :
    2 * (m + 1) * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (supp (Gz n R ab hb wm hm bl kt i)) (m + 1)) r + (m + 1) :=
  LibAccMixWire.mix_modq Q h6 m r (Gz n R ab hb wm hm bl kt) T J hJ
    (red_circ Q n R r (m + 1) ab hb wm hm T bl kt hc hK hkt h0 h1)

end LibAccDep3Red

#print axioms LibAccDep3Red.gsum_congr_eq
#print axioms LibAccDep3Red.mid_val
#print axioms LibAccDep3Red.red_circ
#print axioms LibAccDep3Red.red_modq
