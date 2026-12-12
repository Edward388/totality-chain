/-
  T194 (classifying topos), part 29. found/Gt29 — tools for reading the
  gluing formula at an arbitrary valuation: splitting a valuation into a
  block and the rest, agreement on two blocks, the decoded disjunct, and the
  covering sieve of stages where an explicit disjunct and witness exist.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt28

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

theorem split_val {c : C.Ob} (W : Nat → (M.P.obj c).car) (k : Nat) :
    ∀ n, extLV M (fun j => W (j + k)) (witL M W k) n = W n := fun n =>
  match Nat.decLt n k with
  | isTrue h => witL_val M W k _ n h
  | isFalse h => match not_lt_split h with
    | ⟨j, e⟩ => by
      subst e
      exact shift_val M (fun j => W (j + k)) (witL M W k) k (len_witL M W k) j

theorem agree_blocks {c : C.Ob} (V V' : Nat → (M.P.obj c).car) (ys ys' : List (M.P.obj c).car) (n m : Nat)
    (hl : lenG ys = n) (hl' : lenG ys' = n)
    (h1 : ∀ i, i < n → (M.P.obj c).eqv (extLV M V ys i) (extLV M V' ys' i))
    (h2 : ∀ j, j < m → (M.P.obj c).eqv (V j) (V' j)) :
    ∀ i, i < n + m → (M.P.obj c).eqv (extLV M V ys i) (extLV M V' ys' i) := fun i hi =>
  match Nat.decLt i n with
  | isTrue h => h1 i h
  | isFalse h => match not_lt_split h with
    | ⟨j, e⟩ => by
      subst e
      have hj : j < m := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm n m] at hi; exact hi)
      rw [shift_val M V ys n hl j, shift_val M V' ys' n hl' j]
      exact h2 j hj

/-- the disjunct at an arbitrary valuation W of the glued context -/
theorem disj_at (a b k : Nat) (φF φM : GFm) (hF : FVg (a + b) φF) (hM : FVg (k + b) φM) {c : C.Ob}
    (W : Nat → (M.P.obj c).car) (xs : List (M.P.obj c).car) (hb : lenG xs = b) :
    force J M c (extLV M W xs) (.conj (renG (rF a b k) φF) (renG (rM b k) φM)) ↔
      force J M c (extLV M (extLV M (fun j => W (j + k)) xs) (witL M (fun j => W (j + k)) a)) φF ∧
      force J M c (extLV M (extLV M (fun j => W (j + k)) xs) (witL M W k)) φM :=
  ⟨fun h => (disj_iff J M a b k φF φM hF hM _ _ xs (len_witL M W k) hb).1
      (force_eqval J M (fun n => (extLV_base M (fun i => (split_val M W k i).symm) xs n)) _ h),
   fun h => force_eqval J M (fun n => extLV_base M (split_val M W k) xs n) _
      ((disj_iff J M a b k φF φM hF hM _ _ xs (len_witL M W k) hb).2 h)⟩

section D

variable (A X : SObj) (B : Nat → SObj) (fu mx : Nat → GFm)

def bodyG (n : Nat) : GFm := .conj (renG (rF A.n (B n).n X.n) (fu n)) (renG (rM (B n).n X.n) (mx n))

/-- stages where an explicit disjunct with an explicit witness holds -/
def DecS {c : C.Ob} (W : Nat → (M.P.obj c).car) : Sieve C c where
  S := fun {d} g => ∃ (n : Nat) (xs : List (M.P.obj d).car), lenG xs = (B n).n ∧
    force J M d (extLV M (resV M g W) xs) (bodyG A X B fu mx n)
  resp := fun e ⟨n, xs, hl, h⟩ => ⟨n, xs, hl,
    force_resp J M _ (extLV_eqv M (fun i => M.P.map_resp (W i) e) xs) h⟩
  stable := fun {_ _} {g} ⟨n, xs, hl, h⟩ k => ⟨n, lmapG (M.P.map k) xs, (len_lmapG _ xs).trans hl,
    force_resp J M _ (fun i => (M.P.obj _).trans (res_block M k (resV M g W) xs i)
        (extLV_eqv M (res_comp M g k W) _ i))
      (force_stable J M _ k _ h)⟩

theorem cov_decS {c : C.Ob} (W : Nat → (M.P.obj c).car) (h : force J M c W (glF A X B fu mx)) :
    J.cov (DecS J M A X B fu mx W) :=
  match h.2 with
  | ⟨_, hS, hh⟩ => J.trans hS (fun d f hf => match hh d f hf with
    | ⟨n, hn⟩ => cov_mono J (exN_wit J M _ (B n).n _ hn) (fun _ g ⟨xs, hl, hb⟩ => ⟨n, xs, hl,
        force_resp J M _ (extLV_eqv M (res_comp M f g W) xs) hb⟩))

end D

end Gt

end Found

#print axioms Found.Gt.split_val
#print axioms Found.Gt.agree_blocks
#print axioms Found.Gt.disj_at
#print axioms Found.Gt.DecS
#print axioms Found.Gt.cov_decS
