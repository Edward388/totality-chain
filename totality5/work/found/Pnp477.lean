/-
  T330 piece 477. found/Pnp477 -- with a fixed star set every assignment lies in exactly one choice
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3: the regions of the
  restrictions with star set U partition the cube).

  For a mask u of UM l d and an assignment a there is a choice x of grp k Ds d u (Pnp472) whose
  restriction agrees with a and whose region contains a (choice_exists: the bits are bsOf u a,
  Pnp476, the region comes from Pnp451 cover); two such choices are equal (choice_unique: the bits
  by bsOf_unique, the region by Pnp452 reg_unique).
    * InCh;
    * bsOf_mem, mem_grp_of, choice_exists, choice_unique.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp476
import found.Pnp474
import found.Pnp452
import found.Pnp329
import found.Pnp337
import found.Pnp365
import found.Pnp385
import found.Pnp439
import found.Pnp446
import found.Pnp451
import found.Pnp469
import found.Pnp471
import found.Pnp472

namespace Found.Pnp477

open Found.Pnp329 (Cons)
open Found.Pnp337 (DNF)
open Found.Pnp365 (get)
open Found.Pnp385 (mem_map')
open Found.Pnp439 (BL mem_bl)
open Found.Pnp446 (regs)
open Found.Pnp451 (InReg cover)
open Found.Pnp452 (reg_unique)
open Found.Pnp469 (Choice)
open Found.Pnp471 (UM fill nf um_nf)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp476 (bsOf len_bsOf cons_bsOf bsOf_unique)

/-- The assignment a lies in the choice x. -/
def InCh (k : Nat) (Ds : List DNF) (a : Nat -> Bool) (x : Choice) : Prop :=
  Cons a (get x.1.1) /\ InReg k a Ds (get x.1.1) (x.1.2, x.2)

theorem bsOf_mem (l d : Nat) (u : List Bool) (hu : u ∈ UM l d) (a : Nat -> Bool) : bsOf u 0 a ∈ BL d := by
  have h := mem_bl (bsOf u 0 a)
  rw [len_bsOf a u 0, um_nf l d u hu] at h
  exact h

theorem mem_grp_of (k : Nat) (Ds : List DNF) (d : Nat) (u bs : List Bool) (hbs : bs ∈ BL d)
    (pm : List (Nat × Bool) × List Bool) (hpm : pm ∈ regs k Ds (get (fill u bs))) :
    ((fill u bs, pm.1), pm.2) ∈ grp k Ds d u :=
  Found.Pnp451.mem_bindL_of (fun bs => (regs k Ds (get (fill u bs))).map (fun pm => ((fill u bs, pm.1), pm.2)))
    bs _ (mem_map' _ pm _ hpm) (BL d) hbs

/-- Some choice of the star set u contains a. -/
theorem choice_exists (k : Nat) (Ds : List DNF) (l d : Nat) (u : List Bool) (hu : u ∈ UM l d) (a : Nat -> Bool) :
    Exists fun x => x ∈ grp k Ds d u /\ InCh k Ds a x := by
  obtain ⟨pm, hpm, hin⟩ := cover k a Ds (get (fill u (bsOf u 0 a))) (cons_bsOf a u)
  exact ⟨((fill u (bsOf u 0 a), pm.1), pm.2), mem_grp_of k Ds d u _ (bsOf_mem l d u hu a) pm hpm,
    cons_bsOf a u, hin⟩

/-- At most one choice of the star set u contains a. -/
theorem choice_unique (k : Nat) (Ds : List DNF) (l d : Nat) (u : List Bool) (hu : u ∈ UM l d) (a : Nat -> Bool)
    (x y : Choice) (hx : x ∈ grp k Ds d u) (hy : y ∈ grp k Ds d u) (ix : InCh k Ds a x) (iy : InCh k Ds a y) :
    x = y := by
  obtain ⟨bx, hbx, ex, _⟩ := mem_grp k Ds d u x hx
  obtain ⟨b2, hb2, ey, _⟩ := mem_grp k Ds d u y hy
  have hn : nf u = d := um_nf l d u hu
  have e1 : bx = bsOf u 0 a := bsOf_unique a u bx (by rw [hn]; exact bl_len d bx hbx) (by rw [← ex]; exact ix.1)
  have e2 : b2 = bsOf u 0 a := bsOf_unique a u b2 (by rw [hn]; exact bl_len d b2 hb2) (by rw [← ey]; exact iy.1)
  have ev : x.1.1 = y.1.1 := by rw [ex, ey, e1, e2]
  have iy2 : InReg k a Ds (get x.1.1) (y.1.2, y.2) := by rw [ev]; exact iy.2
  have ep := reg_unique k a Ds (get x.1.1) (x.1.2, x.2) (y.1.2, y.2) ix.2 iy2
  obtain ⟨⟨xv, xp⟩, xm⟩ := x
  obtain ⟨⟨yv, yp⟩, ym⟩ := y
  have e3 : xv = yv := ev
  have e4 : xp = yp := congrArg Prod.fst ep
  have e5 : xm = ym := congrArg Prod.snd ep
  rw [e3, e4, e5]

end Found.Pnp477

#print axioms Found.Pnp477.bsOf_mem
#print axioms Found.Pnp477.mem_grp_of
#print axioms Found.Pnp477.choice_exists
#print axioms Found.Pnp477.choice_unique
