import lib.acc.AccDepGen
import lib.acc.AccZsBlk
/-
  lib/acc/AccLinAbs.lean — T46 shared library, P vs NP cell 5' (round 421, wall W60: linear layers collapse). If
  every bottom gate outputs its own sum mod 6 (hb t y = y for y < 6), the first layer (R, w, h) reads linear forms
  of the inputs: gate i sees sum_j (sum_t w i t * ab t j) x_j mod 6 (wab). lin_absorb: the layer values equal the
  values of bottom gates with weights wab and maps h; lin_circ: a circuit with a linear bottom layer and layers
  (R, w, h) :: L computing MOD_q is a circuit with bottom (wab, h) and layers L computing MOD_q, one layer less.
    sw_gsum, sw_lin, md_gsum, lin_absorb, lin_circ
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccLinAbs
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add)
open LibAccHashAvg (gsum_mul)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay lay up outT up_congr)

/-- the absorbed weights. -/
def wab (w ab : Nat → Nat → Nat) (R : Nat) : Nat → Nat → Nat := fun i j => gsum (fun t => w i t * ab t j) R

theorem sw_gsum (a : Nat → Nat) (x : Nat → Bool) : ∀ n, sw a x n = gsum (fun j => cond (x j) (a j) 0) n
  | 0 => rfl
  | n + 1 => by
    show sw a x n + cond (x n) (a n) 0 = gsum (fun j => cond (x j) (a j) 0) n + cond (x n) (a n) 0
    rw [sw_gsum a x n]

theorem sw_lin (w : Nat → Nat) (ab : Nat → Nat → Nat) (R : Nat) (x : Nat → Bool) : ∀ n,
    sw (fun j => gsum (fun t => w t * ab t j) R) x n = gsum (fun t => w t * sw (ab t) x n) R
  | 0 => (LibAccZsBlk.gsum_zero' _ R (fun _ _ => rfl)).symm
  | n + 1 => by
    show sw (fun j => gsum (fun t => w t * ab t j) R) x n + cond (x n) (gsum (fun t => w t * ab t n) R) 0
      = gsum (fun t => w t * (sw (ab t) x n + cond (x n) (ab t n) 0)) R
    rw [sw_lin w ab R x n, gsum_congr (fun t => w t * (sw (ab t) x n + cond (x n) (ab t n) 0))
      (fun t => w t * sw (ab t) x n + w t * cond (x n) (ab t n) 0) R (fun t _ => Nat.left_distrib _ _ _),
      gsum_add]
    cases x n with
    | true => rfl
    | false =>
      show _ + 0 = _ + gsum (fun t => w t * 0) R
      rw [LibAccZsBlk.gsum_zero' (fun t => w t * 0) R (fun t _ => Nat.mul_zero (w t))]

theorem md_gsum (w f : Nat → Nat) : ∀ R, md 6 (gsum (fun t => w t * md 6 (f t)) R) = md 6 (gsum (fun t => w t * f t) R)
  | 0 => rfl
  | R + 1 => by
    show md 6 (gsum (fun t => w t * md 6 (f t)) R + w R * md 6 (f R)) = md 6 (gsum (fun t => w t * f t) R + w R * f R)
    rw [← md_add_l (by decide : 0 < 6), md_gsum w f R, md_add_l (by decide : 0 < 6),
      ← md_add_r (by decide : 0 < 6), md_mul_r (by decide : 0 < 6), md_add_r (by decide : 0 < 6)]

/-- **A layer over linear bottom gates is a bottom layer.** -/
theorem lin_absorb (n R : Nat) (ab hb w h : Nat → Nat → Nat) (hid : ∀ t y, y < 6 → hb t y = y) (x : Nat → Bool) (i : Nat) :
    lay R w h (fun t => bv n ab hb t x) i = bv n (wab w ab R) h i x := by
  show h i (md 6 (gsum (fun t => w i t * hb t (md 6 (sw (ab t) x n))) R))
    = h i (md 6 (sw (fun j => gsum (fun t => w i t * ab t j) R) x n))
  rw [gsum_congr _ (fun t => w i t * md 6 (sw (ab t) x n)) R
      (fun t _ => by rw [hid t _ (md_lt (by decide : 0 < 6) _)]),
    md_gsum (w i) (fun t => sw (ab t) x n) R, sw_lin (w i) ab R x n]

/-- **Linear bottom layers collapse:** one layer less. -/
theorem lin_circ (Q n R r : Nat) (ab hb w h : Nat → Nat → Nat) (L : List Lay) (T : Nat → Bool)
    (hid : ∀ t y, y < 6 → hb t y = y)
    (hc : ∀ x, outT T r ((R, w, h) :: L) (fun t => bv n ab hb t x) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∀ x, outT T r L (fun i => bv n (wab w ab R) h i x) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0 := by
  intro x
  have e : gsum (up L (lay R w h (fun t => bv n ab hb t x))) r = gsum (up L (fun i => bv n (wab w ab R) h i x)) r :=
    gsum_congr _ _ r (fun i _ => up_congr L _ _ (fun i1 => lin_absorb n R ab hb w h hid x i1) i)
  show T (md 6 (gsum (up L (fun i => bv n (wab w ab R) h i x)) r)) = _
  rw [← e]
  exact hc x

end LibAccLinAbs

#print axioms LibAccLinAbs.sw_gsum
#print axioms LibAccLinAbs.sw_lin
#print axioms LibAccLinAbs.md_gsum
#print axioms LibAccLinAbs.lin_absorb
#print axioms LibAccLinAbs.lin_circ
