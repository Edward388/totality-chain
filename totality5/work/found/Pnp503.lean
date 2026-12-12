/-
  T330 piece 503. found/Pnp503 -- one level in invariant form (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Section 3; the size bookkeeping of Lemma 3.4).

  A choice of the star set u in UM l d has exactly l stars (choice_stars). Hence a layered circuit of
  depth t + 2 whose leaf terms are consistent, of width at most k and on the l + d variables, with at
  most M leaves, gives for every choice x a layered circuit of depth t + 1 whose leaf terms are
  consistent, of width at most k and on the l stars, with at most nb M l k = M (l + M 2^k + 2) leaves
  (nx_step).
    * choice_stars, ok_inS, nx_step.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp502

namespace Found.Pnp503

open Found.Pnp337 (DNF)
open Found.Pnp366 (stars)
open Found.Pnp369 (vk_sound)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS)
open Found.Pnp461 (pre)
open Found.Pnp465 (allT_mono)
open Found.Pnp469 (Ok Choice)
open Found.Pnp471 (UM fill_vk)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp491 (NX)
open Found.Pnp501 (nb)
open Found.Pnp502 (nx_inv2)

theorem choice_stars (k : Nat) (Ds : List DNF) (l d : Nat) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k Ds d u) : stars x.1.1 = l := by
  obtain ⟨bs, hbs, ex, _⟩ := mem_grp k Ds d u x hx
  rw [ex]
  exact (vk_sound (l + d) l _ (fill_vk l d u bs hu (bl_len d bs hbs))).2

theorem ok_inS (N W : Nat) (f : LC) (h : AllT (Ok N W) f) : AllT (InS (fun x => x < N)) f :=
  allT_mono _ _ (fun _ ht => ht.2.1) f h

/-- One level of the depth reduction in invariant form. -/
theorem nx_step (k t : Nat) (hk : 1 <= k) (b : Bool) (f : LC) (l d M : Nat) (hl : Lay (t + 2) b f)
    (hO : AllT (Ok (l + d) k) f) (hM : (lvD f).length <= M) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) :
    Lay (t + 1) b (NX k t b f x) /\ AllT (Ok l k) (NX k t b f x) /\
      (lvD (NX k t b f x)).length <= nb M l k := by
  have h := nx_inv2 k t hk b f l d M hl (ok_inS _ _ f hO) hM u hu x hx
  rw [choice_stars k _ l d u hu x hx] at h
  exact h

end Found.Pnp503

#print axioms Found.Pnp503.choice_stars
#print axioms Found.Pnp503.ok_inS
#print axioms Found.Pnp503.nx_step
