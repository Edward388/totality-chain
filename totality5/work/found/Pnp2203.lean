/-
  T330 piece 2203. found/Pnp2203 -- the easy-witness split for formula witnesses (4th cell, closing
  step: the split of Pnp2202 in the form of Pnp824, ready for a Boolean test of easy formula witnesses).

  For witnesses described by formulas (ExA m F of Pnp824), a Boolean test q whose value true gives a formula
  f with mz f < F |x|, a description of length at most B (|x|) and a witness table tabA (m |x|) f yields
  easy witnesses in the sense of Pnp667 (acc_easy, with d = encA f []). With a fast check of ExA m F, some
  yes-instance x of the diagonal language has q x = false (split_acc). wB is the Boolean form of a witness:
  the length bound and the acceptance bit of the diagonal verifier (wB_wit).
    * acc_easy, split_acc, wB, tand2, wB_wit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2202
import found.Pnp824

namespace Found.Pnp2203

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA mz)
open Found.Pnp268 (Ld bD)
open Found.Pnp667 (Wit FastCheck)
open Found.Pnp824 (ExA tabA exA_enc)

theorem acc_easy (A B : PE) (m F : Nat -> Nat) (q : List Bool -> Bool)
    (hq : forall x, q x = true -> Exists fun f : AF =>
      mz f < F x.length /\ (encA f []).length <= pe B x.length /\ Wit A B x (tabA (m x.length) f)) (x : List Bool)
    (h : q x = true) : Exists fun d : List Bool => d.length <= pe B x.length /\ Wit A B x (ExA m F x d) :=
  match hq x h with
  | Exists.intro f hf => Exists.intro (encA f []) (And.intro hf.2.1 (by rw [exA_enc m F x f hf.1]; exact hf.2.2))

/-- The easy-witness split for formula witnesses. -/
theorem split_acc (A B : PE) (m F : Nat -> Nat) (hF : FastCheck A B (ExA m F)) (q : List Bool -> Bool)
    (hq : forall x, q x = true -> Exists fun f : AF =>
      mz f < F x.length /\ (encA f []).length <= pe B x.length /\ Wit A B x (tabA (m x.length) f)) :
    Exists fun x : List Bool => Ld A B x = true /\ q x = false :=
  Found.Pnp2202.split_easy A B (ExA m F) hF q (acc_easy A B m F q hq)

/-- The Boolean form of a witness of the diagonal language. -/
def wB (A B : PE) (x y : List Bool) : Bool :=
  Nat.ble y.length (pe (bD B) x.length) && Found.Owf4.outBit (Found.Pnp267.vF A B (enc x y))

theorem tand2 (b : Bool) : (true && b) = b := rfl

theorem wB_wit (A B : PE) (x y : List Bool) (h : wB A B x y = true) : Wit A B x y := by
  unfold wB at h
  cases h1 : Nat.ble y.length (pe (bD B) x.length) with
  | false =>
    rw [h1] at h
    exact Bool.noConfusion h
  | true =>
    rw [h1, tand2] at h
    exact And.intro (Nat.le_of_ble_eq_true h1) h

end Found.Pnp2203
#print axioms Found.Pnp2203.acc_easy
#print axioms Found.Pnp2203.split_acc
#print axioms Found.Pnp2203.wB
#print axioms Found.Pnp2203.tand2
#print axioms Found.Pnp2203.wB_wit
