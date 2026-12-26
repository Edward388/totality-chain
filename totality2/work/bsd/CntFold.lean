/-
  bsd/CntFold.lean — T39 goal BB-1c-1 (the point count of stmt/bsdf/Curve.cntMod as a plain double count): the nested
  left folds of cntMod are the double sum over x, y in [0, q) of the indicator of q | F(x, y),
      cntMod E q = cnt2 (fun x y => dvdB q (F E (Int.ofNat x) (Int.ofNat y))) (List.range q) (List.range q).
  First step of the bridge BB-1c from the F_p point count (bsd/CMLegSum.cm_count) to the trace a_p of stmt/bsdf/Curve.
    cntL, cnt2    the counts as recursions over lists
    add_cntL      s + 1 + n = (s + n) + 1 shape lemma
    fold_in       the inner fold: foldl from s adds cntL
    fold_out      the outer fold: foldl from s adds cnt2
    cnt_mod       the statement
  Lean 4 core plus stmt/bsdf/Curve. Proofs by hand.
-/
import stmt.bsdf.Curve

namespace CntFold
open Open.BSDF

/-- The number of list entries with c y = true. -/
def cntL (c : Nat → Bool) : List Nat → Nat
  | [] => 0
  | y :: l => cond (c y) 1 0 + cntL c l

/-- The double count. -/
def cnt2 (c : Nat → Nat → Bool) (ys : List Nat) : List Nat → Nat
  | [] => 0
  | x :: l => cntL (c x) ys + cnt2 c ys l

theorem add_shift (s a n : Nat) : s + a + n = s + (a + n) := Nat.add_assoc s a n

/-- **The inner fold.** -/
theorem fold_in (c : Nat → Bool) : ∀ (l : List Nat) (s : Nat),
    l.foldl (fun s' y => if c y = true then s' + 1 else s') s = s + cntL c l
  | [], s => rfl
  | y :: l, s => by
    show l.foldl (fun s' y => if c y = true then s' + 1 else s') (if c y = true then s + 1 else s)
      = s + (cond (c y) 1 0 + cntL c l)
    cases c y with
    | true =>
      show l.foldl (fun s' y => if c y = true then s' + 1 else s') (s + 1) = s + (1 + cntL c l)
      rw [fold_in c l (s + 1), add_shift]
    | false =>
      show l.foldl (fun s' y => if c y = true then s' + 1 else s') s = s + (0 + cntL c l)
      rw [fold_in c l s, Nat.zero_add]

/-- **The outer fold.** -/
theorem fold_out (c : Nat → Nat → Bool) (ys : List Nat) : ∀ (l : List Nat) (s : Nat),
    l.foldl (fun s x => ys.foldl (fun s' y => if c x y = true then s' + 1 else s') s) s = s + cnt2 c ys l
  | [], s => rfl
  | x :: l, s => by
    show l.foldl (fun s x => ys.foldl (fun s' y => if c x y = true then s' + 1 else s') s)
        (ys.foldl (fun s' y => if c x y = true then s' + 1 else s') s) = s + (cntL (c x) ys + cnt2 c ys l)
    rw [fold_in (c x) ys s, fold_out c ys l (s + cntL (c x) ys), add_shift]

/-- **cntMod as a double count.** -/
theorem cnt_mod (E : WCurve) (q : Nat) :
    cntMod E q = cnt2 (fun x y => dvdB q (F E (Int.ofNat x) (Int.ofNat y))) (List.range q) (List.range q) := by
  show (List.range q).foldl (fun s x => (List.range q).foldl (fun s' y =>
    if dvdB q (F E (Int.ofNat x) (Int.ofNat y)) = true then s' + 1 else s') s) 0 = _
  rw [fold_out (fun x y => dvdB q (F E (Int.ofNat x) (Int.ofNat y))) (List.range q) (List.range q) 0, Nat.zero_add]

end CntFold

#print axioms CntFold.cntL
#print axioms CntFold.cnt2
#print axioms CntFold.add_shift
#print axioms CntFold.fold_in
#print axioms CntFold.fold_out
#print axioms CntFold.cnt_mod
