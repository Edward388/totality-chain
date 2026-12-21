/-
  lib/acc/AccMagRestr.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, step B2-2): ACC0 formulas are
  closed under fixing variables. patch ps z x agrees with z on the positions ps and with x elsewhere. restr ps z f
  replaces each variable at a position of ps by the constant z i (AND of nothing = true, OR of nothing = false).
    ev_restr     evA x (restr ps z f) = evA (patch ps z x) f
    sz_restr     szA (restr ps z f) ≤ szA f + lvA f
    dp_restr     dpA (restr ps z f) ≤ dpA f + 1
    mod_restr    ModLe M f → ModLe M (restr ps z f)
    lb_of_restr  if L is the restriction of Lr by (ps, z) (Lr (patch ps z x) = L x) and no formula of size
                 ≤ s + lv, depth ≤ d + 1, modulus ≤ M computes L, then no formula of size ≤ s, leaves ≤ lv,
                 depth ≤ d, modulus ≤ M computes Lr even on the subcube fixed by (ps, z): hardness of a restriction
                 lifts to the subcube with the loss of AccMagRestr (the restriction step of random-restriction bounds)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCompose

namespace LibAccMagRestr
open Found.Pnp815 LibAccModelTr LibAccCompose

def memN (i : Nat) : List Nat → Bool
  | [] => false
  | j :: ps => Nat.beq i j || memN i ps

def patch (ps : List Nat) (z x : Nat → Bool) (i : Nat) : Bool := cond (memN i ps) (z i) (x i)

def cst (b : Bool) : AF := cond b (.andG .nil) (.orG .nil)

def rsig (ps : List Nat) (z : Nat → Bool) (i : Nat) : AF := cond (memN i ps) (cst (z i)) (.var i)

def restr (ps : List Nat) (z : Nat → Bool) (f : AF) : AF := substA (rsig ps z) f

theorem ev_restr (ps : List Nat) (z x : Nat → Bool) (f : AF) : evA x (restr ps z f) = evA (patch ps z x) f := by
  unfold restr
  rw [ev_sub]
  apply ev_congr
  intro i
  show evA x (cond (memN i ps) (cst (z i)) (.var i)) = cond (memN i ps) (z i) (x i)
  cases memN i ps with
  | true => show evA x (cond (z i) (.andG .nil) (.orG .nil)) = z i; cases z i <;> rfl
  | false => rfl

theorem sz_rsig (ps : List Nat) (z : Nat → Bool) (i : Nat) : szA (rsig ps z i) ≤ 1 := by
  show szA (cond (memN i ps) (cst (z i)) (.var i)) ≤ 1
  cases memN i ps with
  | true => show szA (cond (z i) (.andG .nil) (.orG .nil)) ≤ 1; cases z i <;> exact Nat.le_refl 1
  | false => exact Nat.zero_le 1

theorem dp_rsig (ps : List Nat) (z : Nat → Bool) (i : Nat) : dpA (rsig ps z i) ≤ 1 := by
  show dpA (cond (memN i ps) (cst (z i)) (.var i)) ≤ 1
  cases memN i ps with
  | true => show dpA (cond (z i) (.andG .nil) (.orG .nil)) ≤ 1; cases z i <;> exact Nat.le_refl 1
  | false => exact Nat.zero_le 1

theorem mod_rsig (M : Nat) (ps : List Nat) (z : Nat → Bool) (i : Nat) : ModLe M (rsig ps z i) := by
  show ModLe M (cond (memN i ps) (cst (z i)) (.var i))
  cases memN i ps with
  | true => show ModLe M (cond (z i) (.andG .nil) (.orG .nil)); cases z i <;> exact True.intro
  | false => exact True.intro

theorem sz_restr (ps : List Nat) (z : Nat → Bool) (f : AF) : szA (restr ps z f) ≤ szA f + lvA f :=
  Nat.le_trans (sz_sub (rsig ps z) 1 (sz_rsig ps z) f) (Nat.le_of_eq (congrArg (szA f + ·) (Nat.mul_one _)))

theorem dp_restr (ps : List Nat) (z : Nat → Bool) (f : AF) : dpA (restr ps z f) ≤ dpA f + 1 :=
  dp_sub (rsig ps z) 1 (dp_rsig ps z) f

theorem mod_restr (M : Nat) (ps : List Nat) (z : Nat → Bool) (f : AF) (h : ModLe M f) : ModLe M (restr ps z f) :=
  mod_sub (rsig ps z) M (mod_rsig M ps z) f h

/-- **A lower bound one size class up gives the lower bound for every fixing.** -/
theorem lb_of_restr (L : (Nat → Bool) → Bool) (s lv d M : Nat)
    (h : ∀ f : AF, szA f ≤ s + lv → dpA f ≤ d + 1 → ModLe M f → ∃ x, evA x f ≠ L x)
    (ps : List Nat) (z : Nat → Bool) (Lr : (Nat → Bool) → Bool) (hLr : ∀ x, Lr (patch ps z x) = L x) :
    ∀ f : AF, szA f ≤ s → lvA f ≤ lv → dpA f ≤ d → ModLe M f → ∃ x, evA (patch ps z x) f ≠ Lr (patch ps z x) :=
  fun f hs hl hd hm =>
    match h (restr ps z f) (Nat.le_trans (sz_restr ps z f) (Nat.add_le_add hs hl))
        (Nat.le_trans (dp_restr ps z f) (Nat.add_le_add_right hd 1)) (mod_restr M ps z f hm) with
    | ⟨x, hx⟩ => ⟨x, fun e => hx ((ev_restr ps z x f).trans (e.trans (hLr x)))⟩

end LibAccMagRestr

#print axioms LibAccMagRestr.ev_restr
#print axioms LibAccMagRestr.sz_rsig
#print axioms LibAccMagRestr.dp_rsig
#print axioms LibAccMagRestr.mod_rsig
#print axioms LibAccMagRestr.sz_restr
#print axioms LibAccMagRestr.dp_restr
#print axioms LibAccMagRestr.mod_restr
#print axioms LibAccMagRestr.lb_of_restr
