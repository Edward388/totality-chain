/-
  T330 piece 2371. found/Pnp2371 -- the replay verifier decides the record check (cell 3, step (S0')).

  okR_rec: when the record passes the check RecOk (Pnp2302), the pass of any register accepts (registers from
  regB p on are never touched, stk_free). vOut_iff: the answer vOut p x t of the verifier body (Pnp2370) is true
  exactly when RecOk p x t holds and the replayed answer recOut p x t is true.
    * okR_rec, vOut_true, true_vOut, vOut_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2370

namespace Found.Pnp2371

set_option autoImplicit false

open Found.Pnp20 (Ins)
open Found.Pnp59 (inpR)
open Found.Pnp238 (encP)
open Found.Pnp2302 (regB stk_free RecOk recOut)
open Found.Pnp2365 (okR allOk)
open Found.Pnp2366 (okR_of all_rec rec_all)
open Found.Pnp2367 (and_l and_r)
open Found.Pnp2368 (regB_enc)
open Found.Pnp2370 (vOut)

theorem okR_rec (p : List Ins) (x : List Bool) (t : List (Option Bool)) (h : RecOk p x t) (r : Nat) :
    okR p x t r = true := by
  cases Nat.lt_or_ge r (regB p) with
  | inl hl => exact okR_of p x t r (h.1 r hl) h.2
  | inr hg => exact okR_of p x t r (stk_free p r hg t 0 (inpR x r)).1 h.2

theorem vOut_true (p : List Ins) (x : List Bool) (t : List (Option Bool)) (h : vOut p x t = true) :
    RecOk p x t /\ recOut p x t = true := by
  have h1 := and_l _ _ h
  refine And.intro ?_ (and_r _ _ h)
  exact all_rec p x t ((encP p).length + 1) (Nat.le_trans (regB_enc p) (Nat.le_succ _))
    (Nat.succ_le_succ (Nat.zero_le _)) (and_r _ _ h1)

theorem true_vOut (p : List Ins) (x : List Bool) (t : List (Option Bool)) (h : RecOk p x t) (ho : recOut p x t = true) :
    vOut p x t = true := by
  show ((okR p x t 16 && allOk p x t 0 ((encP p).length + 1)) && recOut p x t) = true
  rw [okR_rec p x t h 16, rec_all p x t _ h, ho]
  rfl

theorem vOut_iff (p : List Ins) (x : List Bool) (t : List (Option Bool)) :
    vOut p x t = true <-> (RecOk p x t /\ recOut p x t = true) :=
  Iff.intro (vOut_true p x t) (fun h => true_vOut p x t h.1 h.2)

end Found.Pnp2371
#print axioms Found.Pnp2371.okR_rec
#print axioms Found.Pnp2371.vOut_true
#print axioms Found.Pnp2371.true_vOut
#print axioms Found.Pnp2371.vOut_iff
