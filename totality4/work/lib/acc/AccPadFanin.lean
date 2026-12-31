/-
  lib/acc/AccPadFanin.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B2): uniform fan-in for
  AccLayerSeed. Padding a nonempty wire list y :: ys with further copies of its first wire up to length n keeps the
  OR and the AND of the inputs, so every gate of a layer may be taken to read exactly n wires.
    rep y m          m copies of y
    padG y ys m      y :: ys ++ rep y m
    anyT_pad, andT_pad   OR / AND of the padded wire list = OR / AND of y :: ys
    len_pad          |padG y ys m| = |ys| + 1 + m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLayerSeed

namespace LibAccPadFanin
open LibAccGateI LibAccRSCount LibAccRSFail

def rep (y : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => y :: rep y m

theorem app_nil' : ∀ xs : List Nat, xs ++ [] = xs
  | [] => rfl
  | x :: xs => by show x :: (xs ++ []) = x :: xs; rw [app_nil' xs]

def padG (y : Nat) (ys : List Nat) (m : Nat) : List Nat := y :: (ys ++ rep y m)

theorem lB_app (b : Nat → Bool) : ∀ xs zs : List Nat, lB b (xs ++ zs) = lB b xs ++ lB b zs
  | [], _ => rfl
  | x :: xs, zs => by show b x :: lB b (xs ++ zs) = b x :: (lB b xs ++ lB b zs); rw [lB_app b xs zs]

theorem anyT_app : ∀ l m : List Bool, anyT (l ++ m) = (anyT l || anyT m)
  | [], m => by show anyT m = (false || anyT m); cases anyT m <;> rfl
  | c :: l, m => by
    show (c || anyT (l ++ m)) = ((c || anyT l) || anyT m)
    rw [anyT_app l m]; cases c <;> cases anyT l <;> cases anyT m <;> rfl

theorem andT_app : ∀ l m : List Bool, andT (l ++ m) = (andT l && andT m)
  | [], m => by show andT m = (true && andT m); cases andT m <;> rfl
  | c :: l, m => by
    show (c && andT (l ++ m)) = ((c && andT l) && andT m)
    rw [andT_app l m]; cases c <;> cases andT l <;> cases andT m <;> rfl

theorem anyT_rep (b : Nat → Bool) (y : Nat) : ∀ m, anyT (lB b (rep y (m + 1))) = b y
  | 0 => by show (b y || false) = b y; cases b y <;> rfl
  | m + 1 => by
    show (b y || anyT (lB b (rep y (m + 1)))) = b y
    rw [anyT_rep b y m]; cases b y <;> rfl

theorem andT_rep (b : Nat → Bool) (y : Nat) : ∀ m, andT (lB b (rep y (m + 1))) = b y
  | 0 => by show (b y && true) = b y; cases b y <;> rfl
  | m + 1 => by
    show (b y && andT (lB b (rep y (m + 1)))) = b y
    rw [andT_rep b y m]; cases b y <;> rfl

/-- **Padding keeps the OR.** -/
theorem anyT_pad (b : Nat → Bool) (y : Nat) (ys : List Nat) : ∀ m,
    anyT (lB b (padG y ys m)) = anyT (lB b (y :: ys))
  | 0 => by
    show (b y || anyT (lB b (ys ++ []))) = (b y || anyT (lB b ys))
    rw [app_nil']
  | m + 1 => by
    show (b y || anyT (lB b (ys ++ rep y (m + 1)))) = (b y || anyT (lB b ys))
    rw [lB_app, anyT_app, anyT_rep]
    cases b y <;> cases anyT (lB b ys) <;> rfl

/-- **Padding keeps the AND.** -/
theorem andT_pad (b : Nat → Bool) (y : Nat) (ys : List Nat) : ∀ m,
    andT (lB b (padG y ys m)) = andT (lB b (y :: ys))
  | 0 => by
    show (b y && andT (lB b (ys ++ []))) = (b y && andT (lB b ys))
    rw [app_nil']
  | m + 1 => by
    show (b y && andT (lB b (ys ++ rep y (m + 1)))) = (b y && andT (lB b ys))
    rw [lB_app, andT_app, andT_rep]
    cases b y <;> cases andT (lB b ys) <;> rfl

theorem len_rep (y : Nat) : ∀ m, (rep y m).length = m
  | 0 => rfl
  | m + 1 => by show (rep y m).length + 1 = m + 1; rw [len_rep y m]

theorem len_app' : ∀ (xs zs : List Nat), (xs ++ zs).length = xs.length + zs.length
  | [], zs => by show zs.length = 0 + zs.length; rw [Nat.zero_add]
  | _ :: xs, zs => by
    show (xs ++ zs).length + 1 = xs.length + 1 + zs.length
    rw [len_app' xs zs, Nat.add_right_comm]

theorem len_pad (y : Nat) (ys : List Nat) (m : Nat) : (padG y ys m).length = ys.length + 1 + m := by
  show (ys ++ rep y m).length + 1 = ys.length + 1 + m
  rw [len_app', len_rep, Nat.add_right_comm]

end LibAccPadFanin

#print axioms LibAccPadFanin.lB_app
#print axioms LibAccPadFanin.anyT_app
#print axioms LibAccPadFanin.andT_app
#print axioms LibAccPadFanin.anyT_pad
#print axioms LibAccPadFanin.andT_pad
#print axioms LibAccPadFanin.len_pad

#print axioms LibAccPadFanin.app_nil'
#print axioms LibAccPadFanin.anyT_rep
#print axioms LibAccPadFanin.andT_rep
#print axioms LibAccPadFanin.len_rep
#print axioms LibAccPadFanin.len_app'
