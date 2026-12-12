/-
  T330 piece 501. found/Pnp501 -- one level of the counting algorithm keeps the invariant with a
  leaf bound (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the size
  bookkeeping of Lemma 3.4 with the region constraints inside the circuits).

  If f is a layered circuit of depth t + 2 with at most M leaves and x is a choice whose path has at
  most P literals, then the next-level circuit NX x is layered of depth t + 1, its leaf terms are
  consistent, of width at most k and on the stars of x, and it has at most
      nb M P k = M * (P + M * 2^k + 2)
  leaves (nx_inv). The bound is monotone in M and P (nb_mono).
    * nb, mul_le_mul', nb_mono, nx_inv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp500
import lib.Semi

namespace Found.Pnp501

open Found.Pnp366 (stars)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS)
open Found.Pnp439 (p2)
open Found.Pnp461 (pre)
open Found.Pnp469 (Ok Choice lv_pre)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp)
open Found.Pnp491 (NX lay_NX)
open Found.Pnp500 (mul_mono mul_mono_r nx_ok nx_lv)

/-- The leaf bound after one level. -/
def nb (M P k : Nat) : Nat := M * ((P + (M * p2 k + 1)) + 1)

theorem mul_le_mul' (a b c d : Nat) (h1 : a <= b) (h2 : c <= d) : a * c <= b * d :=
  Nat.le_trans (mul_mono a b h1 c) (mul_mono_r b c d h2)

theorem nb_mono (M M' P P' k : Nat) (hM : M <= M') (hP : P <= P') : nb M P k <= nb M' P' k :=
  mul_le_mul' _ _ _ _ hM
    (Nat.succ_le_succ (Nat.add_le_add hP (Nat.succ_le_succ (mul_mono _ _ hM _))))

/-- One level keeps the invariant, with the leaf bound nb. -/
theorem nx_inv (k t : Nat) (hk : 1 <= k) (b : Bool) (f : LC) (l d M P : Nat) (hl : Lay (t + 2) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (hM : (lvD f).length <= M) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) (hP : x.1.2.length <= P) :
    Lay (t + 1) b (NX k t b f x) /\ AllT (Ok (stars x.1.1) k) (NX k t b f x) /\
      (lvD (NX k t b f x)).length <= nb M P k := by
  refine ⟨lay_NX k t b f l d hl hS u hu x hx, nx_ok k t hk b f l d hl hS u hu x hx, ?_⟩
  have h1 := nx_lv k t b f l d hl hS u hu x hx
  rw [lv_pre] at h1
  exact Nat.le_trans h1 (nb_mono _ _ _ _ k hM hP)

end Found.Pnp501

#print axioms Found.Pnp501.mul_le_mul'
#print axioms Found.Pnp501.nb_mono
#print axioms Found.Pnp501.nx_inv
