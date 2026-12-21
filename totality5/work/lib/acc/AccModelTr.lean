/-
  lib/acc/AccModelTr.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C1): the translation of a
  formula of window 5's model found/Pnp815 into the form taken by acc_sym_closed_m. lib/acc uses the model's own AF, evA,
  szA and dpA, so only three things change: a variable i ≥ n is read as variable n (tr; an assignment that is false
  from n on, such as asg of a list of length n, gives it the same value), a MOD 0 gate (which is the OR of its inputs)
  becomes an OR gate, and the result is put under a one-input AND (wrapA) so the depth is at least 1.
    ev_tr      x i = x n for i ≥ n  ⇒  evA x (tr n f) = evA x f
    sz_tr, dp_tr, fan_tr   size, depth and fan-in unchanged
    vars_tr    VarsOK (n + 1) (tr n f)
    mods_tr    ModLe M f  ⇒  every MOD gate of tr n f has 1 ≤ m ≤ M
    maxEF_le   facMaxE (fac m) ≤ E for those m  ⇒  maxEF fac f ≤ E
    ev_wrap, sz_wrap, dp_wrap, fan_wrap   the one-input AND
  ModLe is the definition of window 5's modLe (found/Pnp827).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFactor

namespace LibAccModelTr
open Found.Pnp815 LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos

mutual
/-- variables i ≥ n read as variable n, MOD 0 as OR. -/
def tr (n : Nat) : AF → AF
  | .var i => match Nat.blt i n with
    | true => .var i
    | false => .var n
  | .neg f => .neg (tr n f)
  | .andG l => .andG (trL n l)
  | .orG l => .orG (trL n l)
  | .modG m l => match m with
    | 0 => .orG (trL n l)
    | m + 1 => .modG (m + 1) (trL n l)
def trL (n : Nat) : AFL → AFL
  | .nil => .nil
  | .cons f l => .cons (tr n f) (trL n l)
end

mutual
/-- every MOD gate has modulus at most M (window 5's modLe, found/Pnp827). -/
def ModLe (M : Nat) : AF → Prop
  | .var _ => True
  | .neg f => ModLe M f
  | .andG l => ModLeL M l
  | .orG l => ModLeL M l
  | .modG m l => m ≤ M ∧ ModLeL M l
def ModLeL (M : Nat) : AFL → Prop
  | .nil => True
  | .cons f l => ModLe M f ∧ ModLeL M l
end

/-- MOD 0 is OR. -/
theorem mod0 (x : Nat → Bool) : ∀ l : AFL, (match cntM x 0 l with | 0 => false | _ + 1 => true) = anyA x l
  | .nil => rfl
  | .cons f l => by
    show (match (match evA x f with | true => wrapM 0 (cntM x 0 l + 1) | false => cntM x 0 l) with
      | 0 => false | _ + 1 => true) = (evA x f || anyA x l)
    cases evA x f with
    | true => rfl
    | false => exact mod0 x l

theorem ge_of_blt {i n : Nat} (h : Nat.blt i n = false) : n ≤ i :=
  match Nat.lt_or_ge i n with
  | Or.inl h1 => absurd (Nat.ble_eq_true_of_le h1) (fun h2 => Bool.noConfusion (h.symm.trans h2))
  | Or.inr h1 => h1

section
variable (n : Nat) (x : Nat → Bool) (hx : ∀ i, n ≤ i → x i = x n)
include hx

set_option linter.unusedSectionVars false in
mutual
theorem ev_tr : ∀ f : AF, evA x (tr n f) = evA x f
  | .var i => by
    show evA x (match Nat.blt i n with | true => .var i | false => .var n) = x i
    cases h : Nat.blt i n with
    | true => rfl
    | false => exact (hx i (ge_of_blt h)).symm
  | .neg f => by
    show (!(evA x (tr n f))) = !(evA x f)
    rw [ev_tr f]
  | .andG l => all_tr l
  | .orG l => any_tr l
  | .modG 0 l => by
    show anyA x (trL n l) = (match cntM x 0 l with | 0 => false | _ + 1 => true)
    rw [any_tr l, mod0]
  | .modG (m + 1) l => by
    show (match cntM x (m + 1) (trL n l) with | 0 => false | _ + 1 => true) =
      (match cntM x (m + 1) l with | 0 => false | _ + 1 => true)
    rw [cnt_tr (m + 1) l]
theorem all_tr : ∀ l : AFL, allA x (trL n l) = allA x l
  | .nil => rfl
  | .cons f l => by
    show (evA x (tr n f) && allA x (trL n l)) = (evA x f && allA x l)
    rw [ev_tr f, all_tr l]
theorem any_tr : ∀ l : AFL, anyA x (trL n l) = anyA x l
  | .nil => rfl
  | .cons f l => by
    show (evA x (tr n f) || anyA x (trL n l)) = (evA x f || anyA x l)
    rw [ev_tr f, any_tr l]
theorem cnt_tr (m : Nat) : ∀ l : AFL, cntM x m (trL n l) = cntM x m l
  | .nil => rfl
  | .cons f l => by
    show (match evA x (tr n f) with | true => wrapM m (cntM x m (trL n l) + 1) | false => cntM x m (trL n l)) =
      (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l)
    rw [ev_tr f, cnt_tr m l]
end

end

mutual
theorem sz_tr (n : Nat) : ∀ f : AF, szA (tr n f) = szA f
  | .var i => by
    show szA (match Nat.blt i n with | true => .var i | false => .var n) = 0
    cases Nat.blt i n <;> rfl
  | .neg f => congrArg (· + 1) (sz_tr n f)
  | .andG l => congrArg (· + 1) (szL_tr n l)
  | .orG l => congrArg (· + 1) (szL_tr n l)
  | .modG 0 l => congrArg (· + 1) (szL_tr n l)
  | .modG (_ + 1) l => congrArg (· + 1) (szL_tr n l)
theorem szL_tr (n : Nat) : ∀ l : AFL, szL (trL n l) = szL l
  | .nil => rfl
  | .cons f l => by
    show szA (tr n f) + szL (trL n l) = szA f + szL l
    rw [sz_tr n f, szL_tr n l]
end

mutual
theorem dp_tr (n : Nat) : ∀ f : AF, dpA (tr n f) = dpA f
  | .var i => by
    show dpA (match Nat.blt i n with | true => .var i | false => .var n) = 0
    cases Nat.blt i n <;> rfl
  | .neg f => dp_tr n f
  | .andG l => congrArg (· + 1) (dpL_tr n l)
  | .orG l => congrArg (· + 1) (dpL_tr n l)
  | .modG 0 l => congrArg (· + 1) (dpL_tr n l)
  | .modG (_ + 1) l => congrArg (· + 1) (dpL_tr n l)
theorem dpL_tr (n : Nat) : ∀ l : AFL, dpL (trL n l) = dpL l
  | .nil => rfl
  | .cons f l => by
    show Nat.max (dpA (tr n f)) (dpL (trL n l)) = Nat.max (dpA f) (dpL l)
    rw [dp_tr n f, dpL_tr n l]
end

theorem len_trL (n : Nat) : ∀ l : AFL, lenL (trL n l) = lenL l
  | .nil => rfl
  | .cons _ l => congrArg (· + 1) (len_trL n l)

mutual
theorem fan_tr (n : Nat) : ∀ f : AF, fanA (tr n f) = fanA f
  | .var i => by
    show fanA (match Nat.blt i n with | true => .var i | false => .var n) = 0
    cases Nat.blt i n <;> rfl
  | .neg f => fan_tr n f
  | .andG l => by
    show Nat.max (lenL (trL n l)) (fanL (trL n l)) = Nat.max (lenL l) (fanL l)
    rw [len_trL n l, fanL_tr n l]
  | .orG l => by
    show Nat.max (lenL (trL n l)) (fanL (trL n l)) = Nat.max (lenL l) (fanL l)
    rw [len_trL n l, fanL_tr n l]
  | .modG 0 l => by
    show Nat.max (lenL (trL n l)) (fanL (trL n l)) = Nat.max (lenL l) (fanL l)
    rw [len_trL n l, fanL_tr n l]
  | .modG (_ + 1) l => by
    show Nat.max (lenL (trL n l)) (fanL (trL n l)) = Nat.max (lenL l) (fanL l)
    rw [len_trL n l, fanL_tr n l]
theorem fanL_tr (n : Nat) : ∀ l : AFL, fanL (trL n l) = fanL l
  | .nil => rfl
  | .cons f l => by
    show Nat.max (fanA (tr n f)) (fanL (trL n l)) = Nat.max (fanA f) (fanL l)
    rw [fan_tr n f, fanL_tr n l]
end

mutual
theorem vars_tr (n : Nat) : ∀ f : AF, VarsOK (n + 1) (tr n f)
  | .var i => by
    show VarsOK (n + 1) (match Nat.blt i n with | true => .var i | false => .var n)
    cases h : Nat.blt i n with
    | true => exact Nat.lt_succ_of_lt (Nat.le_of_ble_eq_true h)
    | false => exact Nat.lt_succ_self n
  | .neg f => vars_tr n f
  | .andG l => varsL_tr n l
  | .orG l => varsL_tr n l
  | .modG 0 l => varsL_tr n l
  | .modG (_ + 1) l => varsL_tr n l
theorem varsL_tr (n : Nat) : ∀ l : AFL, VarsOKL (n + 1) (trL n l)
  | .nil => trivial
  | .cons f l => ⟨vars_tr n f, varsL_tr n l⟩
end

mutual
theorem mods_tr (n M : Nat) : ∀ f : AF, ModLe M f → ModsOK (fun m => 1 ≤ m ∧ m ≤ M) (tr n f)
  | .var i, _ => by
    show ModsOK _ (match Nat.blt i n with | true => .var i | false => .var n)
    cases Nat.blt i n <;> exact trivial
  | .neg f, h => mods_tr n M f h
  | .andG l, h => modsL_tr n M l h
  | .orG l, h => modsL_tr n M l h
  | .modG 0 l, h => modsL_tr n M l h.2
  | .modG (m + 1) l, h => ⟨⟨Nat.le_add_left 1 m, h.1⟩, modsL_tr n M l h.2⟩
theorem modsL_tr (n M : Nat) : ∀ l : AFL, ModLeL M l → ModsOKL (fun m => 1 ≤ m ∧ m ≤ M) (trL n l)
  | .nil, _ => trivial
  | .cons f l, h => ⟨mods_tr n M f h.1, modsL_tr n M l h.2⟩
end

section
variable (fac : Nat → List (Nat × Nat)) (E : Nat) (P : Nat → Prop) (hP : ∀ m, P m → facMaxE (fac m) ≤ E)
include hP

set_option linter.unusedSectionVars false in
mutual
theorem maxEF_le : ∀ f : AF, ModsOK P f → maxEF fac f ≤ E
  | .var _, _ => Nat.zero_le E
  | .neg f, h => maxEF_le f h
  | .andG l, h => maxEL_le l h
  | .orG l, h => maxEL_le l h
  | .modG m l, h => LibAccMixedSize.maxN_le (hP m h.1) (maxEL_le l h.2)
theorem maxEL_le : ∀ l : AFL, ModsOKL P l → maxEL fac l ≤ E
  | .nil, _ => Nat.zero_le E
  | .cons f l, h => LibAccMixedSize.maxN_le (maxEF_le f h.1) (maxEL_le l h.2)
end

end

/-- a one-input AND. -/
def wrapA (g : AF) : AF := .andG (.cons g .nil)

theorem max_le' {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : Nat.max a b ≤ c := by
  show (if a ≤ b then b else a) ≤ c
  cases Nat.decLe a b with
  | isTrue _ => exact hb
  | isFalse _ => exact ha

theorem ev_wrap (x : Nat → Bool) (g : AF) : evA x (wrapA g) = evA x g := by
  show (evA x g && true) = evA x g
  cases evA x g <;> rfl

theorem sz_wrap (g : AF) : szA (wrapA g) = szA g + 1 := rfl

theorem dp_wrap (g : AF) : 1 ≤ dpA (wrapA g) ∧ dpA (wrapA g) ≤ dpA g + 1 :=
  ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (max_le' (Nat.le_refl _) (Nat.zero_le _))⟩

theorem fan_wrap (g : AF) (B : Nat) (h1 : 1 ≤ B) (h : fanA g ≤ B) : fanA (wrapA g) ≤ B :=
  max_le' h1 (max_le' h (Nat.zero_le B))

theorem vars_wrap (k : Nat) (g : AF) (h : VarsOK k g) : VarsOK k (wrapA g) := ⟨h, trivial⟩

theorem mods_wrap (P : Nat → Prop) (g : AF) (h : ModsOK P g) : ModsOK P (wrapA g) := ⟨h, trivial⟩

theorem maxEF_wrap (fac : Nat → List (Nat × Nat)) (E : Nat) (g : AF) (h : maxEF fac g ≤ E) : maxEF fac (wrapA g) ≤ E :=
  LibAccMixedSize.maxN_le h (Nat.zero_le E)

end LibAccModelTr

#print axioms LibAccModelTr.mod0
#print axioms LibAccModelTr.ge_of_blt
#print axioms LibAccModelTr.ev_tr
#print axioms LibAccModelTr.all_tr
#print axioms LibAccModelTr.any_tr
#print axioms LibAccModelTr.cnt_tr
#print axioms LibAccModelTr.sz_tr
#print axioms LibAccModelTr.szL_tr
#print axioms LibAccModelTr.dp_tr
#print axioms LibAccModelTr.dpL_tr
#print axioms LibAccModelTr.len_trL
#print axioms LibAccModelTr.fan_tr
#print axioms LibAccModelTr.fanL_tr
#print axioms LibAccModelTr.vars_tr
#print axioms LibAccModelTr.varsL_tr
#print axioms LibAccModelTr.mods_tr
#print axioms LibAccModelTr.modsL_tr
#print axioms LibAccModelTr.maxEF_le
#print axioms LibAccModelTr.maxEL_le
#print axioms LibAccModelTr.max_le'
#print axioms LibAccModelTr.ev_wrap
#print axioms LibAccModelTr.sz_wrap
#print axioms LibAccModelTr.dp_wrap
#print axioms LibAccModelTr.fan_wrap
#print axioms LibAccModelTr.vars_wrap
#print axioms LibAccModelTr.mods_wrap
#print axioms LibAccModelTr.maxEF_wrap
