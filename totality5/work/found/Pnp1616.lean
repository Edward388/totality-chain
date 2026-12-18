/-
  T330 piece 1616. found/Pnp1616 -- covering depends only on the keys (route (a)-2, PNP_MAP note 91
  progress 256): two node lists wOf blk a n and wOf blk b n (Pnp1466) with the same keys find the same
  nodes (lk_rel of Pnp1476 with the trivial relation), so one covers a block iff the other does
  (covw_keys). In particular the recursive value list wRec over the checked items (Pnp1472, wrec_wOf)
  covers block j iff the table value list over the same items does (covw_rec).

  lk_keys, covw_keys, covw_rec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1476

namespace Found.Pnp1616

open Found.Pnp1279 (lk CovW)
open Found.Pnp1466 (wOf)
open Found.Pnp1472 (wRec vR wrec_wOf)

theorem lk_keys {α β : Type} (blk : Nat -> Nat) (a : Nat -> α) (b : Nat -> β) (n u : Nat) (x : α)
    (h : lk (wOf blk a n) u = some x) : Exists fun y => lk (wOf blk b n) u = some y := by
  cases Found.Pnp1476.lk_rel (fun _ _ => True) blk a b u n (fun _ _ => True.intro) with
  | inl hn =>
    have e : (none : Option α) = some x := hn.1.symm.trans h
    cases e
  | inr hs =>
    obtain ⟨_, y, _, hy, _⟩ := hs
    exact ⟨y, hy⟩

theorem covw_keys {α β : Type} (pr : Nat -> List Nat) (J : Nat -> Bool) (blk : Nat -> Nat) (a : Nat -> α) (b : Nat -> β)
    (n j : Nat) (h : CovW pr J (wOf blk a n) j) : CovW pr J (wOf blk b n) j := fun u hu hJ => by
  obtain ⟨x, hx⟩ := h u hu hJ
  exact lk_keys blk a b n u x hx

theorem covw_rec {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (blk : Nat -> Nat) (val : Nat -> α) (n j : Nat) (h : CovW pr J (wOf blk val n) j) :
    CovW pr J (wRec d pr F J g blk n) j := by
  rw [wrec_wOf d pr F J g blk n]
  exact covw_keys pr J blk val (vR d pr F J g blk) n j h

end Found.Pnp1616

#print axioms Found.Pnp1616.lk_keys
#print axioms Found.Pnp1616.covw_keys
#print axioms Found.Pnp1616.covw_rec
