import lib.acc.AccLinAbs
/-
  lib/acc/AccUp6.lean — T46 shared library, P vs NP cell 5' (round 422, wall W60: values matter only mod 6). Every
  gate reads the values of the gates below only through a weighted sum mod 6, and the top gate too. lay6: bottom
  values that agree mod 6 give equal layer values; out6: equal outputs of the whole circuit (any depth). norm_circ:
  the bottom maps can be replaced by their residues mod 6 (hb t y ↦ hb t y mod 6), and ind_split: a residue map is
  the sum of its values at the six residues times indicators, which is the first step of splitting a non-linear
  bottom gate into indicator gates.
    md_wsum, lay6, out6, norm_circ, ind_split
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccUp6
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay lay up outT up_congr)
open LibAccLinAbs (md_gsum)

theorem md_wsum (w v v' : Nat → Nat) (R : Nat) (h : ∀ t, md 6 (v t) = md 6 (v' t)) :
    md 6 (gsum (fun t => w t * v t) R) = md 6 (gsum (fun t => w t * v' t) R) := by
  rw [← md_gsum w v R, ← md_gsum w v' R, gsum_congr _ (fun t => w t * md 6 (v' t)) R (fun t _ => by rw [h t])]

theorem lay6 (R : Nat) (w h : Nat → Nat → Nat) (v v' : Nat → Nat) (e : ∀ t, md 6 (v t) = md 6 (v' t)) (i : Nat) :
    lay R w h v i = lay R w h v' i := by
  show h i (md 6 (gsum (fun t => w i t * v t) R)) = h i (md 6 (gsum (fun t => w i t * v' t) R))
  rw [md_wsum (w i) v v' R e]

/-- **Bottom values that agree mod 6 give the same circuit output.** -/
theorem out6 (T : Nat → Bool) (r : Nat) : ∀ (L : List Lay) (v v' : Nat → Nat), (∀ t, md 6 (v t) = md 6 (v' t)) →
    outT T r L v = outT T r L v'
  | [], v, v', e => by
    show T (md 6 (gsum v r)) = T (md 6 (gsum v' r))
    have := md_wsum (fun _ => 1) v v' r e
    rw [gsum_congr (fun t => 1 * v t) v r (fun t _ => Nat.one_mul _),
      gsum_congr (fun t => 1 * v' t) v' r (fun t _ => Nat.one_mul _)] at this
    rw [this]
  | (R, w, h) :: L, v, v', e => by
    show T (md 6 (gsum (up L (lay R w h v)) r)) = T (md 6 (gsum (up L (lay R w h v')) r))
    rw [gsum_congr _ _ r (fun i _ => up_congr L _ _ (lay6 R w h v v' e) i)]

/-- **Bottom maps only matter mod 6.** -/
theorem norm_circ (Q n r : Nat) (ab hb : Nat → Nat → Nat) (L : List Lay) (T : Nat → Bool)
    (hc : ∀ x, outT T r L (fun t => bv n ab hb t x) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∀ x, outT T r L (fun t => bv n ab (fun t y => md 6 (hb t y)) t x) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0 :=
  fun x => (out6 T r L _ _ (fun t => md_md (by decide : 0 < 6) _)).trans (hc x)

/-- the six indicator terms of a map at y < 6. -/
def isum (g : Nat → Nat) (y : Nat) : Nat :=
  cond (Nat.beq y 0) (g 0) 0 + cond (Nat.beq y 1) (g 1) 0 + cond (Nat.beq y 2) (g 2) 0 +
  cond (Nat.beq y 3) (g 3) 0 + cond (Nat.beq y 4) (g 4) 0 + cond (Nat.beq y 5) (g 5) 0

/-- **A map on residues is the sum of its values times indicators.** -/
theorem ind_split (g : Nat → Nat) (y : Nat) (hy : y < 6) : g y = isum g y :=
  match y, hy with
  | 0, _ => rfl
  | 1, _ => (Nat.zero_add (g 1)).symm
  | 2, _ => (Nat.zero_add (g 2)).symm
  | 3, _ => (Nat.zero_add (g 3)).symm
  | 4, _ => (Nat.zero_add (g 4)).symm
  | 5, _ => (Nat.zero_add (g 5)).symm
  | k + 6, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))

end LibAccUp6

#print axioms LibAccUp6.md_wsum
#print axioms LibAccUp6.lay6
#print axioms LibAccUp6.out6
#print axioms LibAccUp6.norm_circ
#print axioms LibAccUp6.ind_split
