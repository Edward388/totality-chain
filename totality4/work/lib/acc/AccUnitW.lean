/-
  lib/acc/AccUnitW.lean — T46 shared library, P vs NP cell 5' (round 1292, unit route for W66, weight sums of a unit).
  A unit is a list of distinct positions ps with two value functions; mk ps f is the patch setting each position i of
  ps to f i. cntW_mk: the weighted count after the patch is the count after the all-false patch plus wsum ws ps f;
  cntB_mk: the same for the number of ones (csum). unit_w / unit_c: switching a unit from a to b shifts every
  weighted count and the number of ones by amounts that do not depend on the input. neutral_gW: a gate whose weight
  sums over the unit agree mod 6 for a and b takes the same value in both states.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPatch
import lib.acc.AccSymLCirc
namespace LibAccUnitW
open LibMod (md)
open LibAccXm6W (cntW gW)
open LibAccSqAdd (wAt setB)
open LibAccPatch (ap NotIn set_ap)
open LibAccB2Walsh (cntB)
open LibAccUncSens (len_setB)

def mk : List Nat → (Nat → Bool) → List (Nat × Bool)
  | [], _ => []
  | i :: ps, f => (i, f i) :: mk ps f

def wsum (ws : List Nat) : List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | i :: ps, f => cond (f i) (wAt ws i) 0 + wsum ws ps f

def csum : List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | i :: ps, f => cond (f i) 1 0 + csum ps f

def NotInL (i : Nat) : List Nat → Prop
  | [] => True
  | j :: ps => i ≠ j ∧ NotInL i ps

def Nodup : List Nat → Prop
  | [] => True
  | i :: ps => NotInL i ps ∧ Nodup ps

def LtL (n : Nat) : List Nat → Prop
  | [] => True
  | p :: ps => p < n ∧ LtL n ps

def ff : Nat → Bool := fun _ => false

theorem notIn_mk (i : Nat) (f : Nat → Bool) : ∀ ps : List Nat, NotInL i ps → NotIn i (mk ps f)
  | [], _ => trivial
  | _ :: ps, h => ⟨h.1, notIn_mk i f ps h.2⟩

theorem len_ap : ∀ (P : List (Nat × Bool)) (x : List Bool), (ap x P).length = x.length
  | [], _ => rfl
  | s :: P, x => by show (ap (setB x s.1 s.2) P).length = x.length; rw [len_ap P, len_setB]

theorem cntW_split : ∀ (ws : List Nat) (x : List Bool) (i : Nat) (a : Bool), i < x.length →
    cntW ws (setB x i a) = cntW ws (setB x i false) + cond a (wAt ws i) 0
  | [], _, _, a, _ => by cases a <;> rfl
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | w :: ws, b :: x, 0, a, _ => by
    show cond a (w + cntW ws x) (cntW ws x) = cntW ws x + cond a w 0
    cases a
    · rfl
    · exact Nat.add_comm _ _
  | w :: ws, b :: x, i + 1, a, h => by
    show cond b (w + cntW ws (setB x i a)) (cntW ws (setB x i a)) =
      cond b (w + cntW ws (setB x i false)) (cntW ws (setB x i false)) + cond a (wAt ws i) 0
    rw [cntW_split ws x i a (Nat.lt_of_succ_lt_succ h)]
    cases b
    · rfl
    · show w + (cntW ws (setB x i false) + cond a (wAt ws i) 0) = w + cntW ws (setB x i false) + cond a (wAt ws i) 0
      rw [Nat.add_assoc]

theorem cntB_split : ∀ (x : List Bool) (i : Nat) (a : Bool), i < x.length →
    cntB (setB x i a) = cntB (setB x i false) + cond a 1 0
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | b :: x, 0, a, _ => by
    show cond a (cntB x + 1) (cntB x) = cntB x + cond a 1 0
    cases a <;> rfl
  | b :: x, i + 1, a, h => by
    show cond b (cntB (setB x i a) + 1) (cntB (setB x i a)) =
      cond b (cntB (setB x i false) + 1) (cntB (setB x i false)) + cond a 1 0
    rw [cntB_split x i a (Nat.lt_of_succ_lt_succ h)]
    cases b
    · rfl
    · show cntB (setB x i false) + cond a 1 0 + 1 = cntB (setB x i false) + 1 + cond a 1 0
      rw [Nat.add_assoc, Nat.add_comm (cond a 1 0) 1, ← Nat.add_assoc]

theorem cntW_mk (ws : List Nat) (f : Nat → Bool) : ∀ (ps : List Nat) (x : List Bool), Nodup ps → LtL x.length ps →
    cntW ws (ap x (mk ps f)) = cntW ws (ap x (mk ps ff)) + wsum ws ps f
  | [], _, _, _ => rfl
  | i :: ps, x, hd, hl => by
    show cntW ws (ap (setB x i (f i)) (mk ps f)) = cntW ws (ap (setB x i false) (mk ps ff)) + (cond (f i) (wAt ws i) 0 + wsum ws ps f)
    rw [cntW_mk ws f ps _ hd.2 (by rw [len_setB]; exact hl.2), ← set_ap i (f i) (mk ps ff) x (notIn_mk i ff ps hd.1),
      ← set_ap i false (mk ps ff) x (notIn_mk i ff ps hd.1),
      cntW_split ws _ i (f i) (by rw [len_ap]; exact hl.1), Nat.add_assoc]

theorem cntB_mk (f : Nat → Bool) : ∀ (ps : List Nat) (x : List Bool), Nodup ps → LtL x.length ps →
    cntB (ap x (mk ps f)) = cntB (ap x (mk ps ff)) + csum ps f
  | [], _, _, _ => rfl
  | i :: ps, x, hd, hl => by
    show cntB (ap (setB x i (f i)) (mk ps f)) = cntB (ap (setB x i false) (mk ps ff)) + (cond (f i) 1 0 + csum ps f)
    rw [cntB_mk f ps _ hd.2 (by rw [len_setB]; exact hl.2), ← set_ap i (f i) (mk ps ff) x (notIn_mk i ff ps hd.1),
      ← set_ap i false (mk ps ff) x (notIn_mk i ff ps hd.1),
      cntB_split _ i (f i) (by rw [len_ap]; exact hl.1), Nat.add_assoc]

/-- **unit_w.** -/
theorem unit_w (ws : List Nat) (ps : List Nat) (a b : Nat → Bool) (x : List Bool) (hd : Nodup ps) (hl : LtL x.length ps) :
    cntW ws (ap x (mk ps b)) + wsum ws ps a = cntW ws (ap x (mk ps a)) + wsum ws ps b := by
  rw [cntW_mk ws b ps x hd hl, cntW_mk ws a ps x hd hl]; lib_nat

/-- **unit_c.** -/
theorem unit_c (ps : List Nat) (a b : Nat → Bool) (x : List Bool) (hd : Nodup ps) (hl : LtL x.length ps) :
    cntB (ap x (mk ps b)) + csum ps a = cntB (ap x (mk ps a)) + csum ps b := by
  rw [cntB_mk b ps x hd hl, cntB_mk a ps x hd hl]; lib_nat

theorem gval_md (t : Nat) : LibAccSymLCirc.gval t = LibAccSymLCirc.gval (md 6 t) := by
  have e := LibMod.spec 6 t
  generalize md 6 t = r at e
  generalize LibMod.dv 6 t = q at e
  rw [e, show 6 * q + r = r + 6 * q from Nat.add_comm _ _, LibAccSymLCirc.gval6]

theorem gW_gval (ws : List Nat) (c : Nat) (x : List Bool) : gW ws c x = LibAccSymLCirc.gval (cntW ws x + c) := rfl

/-- **neutral_gW.** -/
theorem neutral_gW (ws : List Nat) (c : Nat) (ps : List Nat) (a b : Nat → Bool) (x : List Bool) (hd : Nodup ps)
    (hl : LtL x.length ps) (hn : md 6 (wsum ws ps b) = md 6 (wsum ws ps a)) :
    gW ws c (ap x (mk ps b)) = gW ws c (ap x (mk ps a)) := by
  rw [gW_gval, gW_gval, cntW_mk ws b ps x hd hl, cntW_mk ws a ps x hd hl, gval_md, gval_md (_ + wsum ws ps a + c)]
  have six : 0 < 6 := Nat.succ_pos 5
  refine congrArg LibAccSymLCirc.gval ?_
  rw [show cntW ws (ap x (mk ps ff)) + wsum ws ps b + c = wsum ws ps b + (cntW ws (ap x (mk ps ff)) + c) by lib_nat,
    show cntW ws (ap x (mk ps ff)) + wsum ws ps a + c = wsum ws ps a + (cntW ws (ap x (mk ps ff)) + c) by lib_nat,
    LibMod.md_add six, hn, ← LibMod.md_add six]

end LibAccUnitW

#print axioms LibAccUnitW.notIn_mk
#print axioms LibAccUnitW.len_ap
#print axioms LibAccUnitW.cntW_split
#print axioms LibAccUnitW.cntB_split
#print axioms LibAccUnitW.cntW_mk
#print axioms LibAccUnitW.cntB_mk
#print axioms LibAccUnitW.unit_w
#print axioms LibAccUnitW.unit_c
#print axioms LibAccUnitW.gval_md
#print axioms LibAccUnitW.gW_gval
#print axioms LibAccUnitW.neutral_gW
