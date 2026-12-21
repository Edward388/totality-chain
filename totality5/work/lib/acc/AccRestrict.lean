/-
  lib/acc/AccRestrict.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C2): absorbing the first k
  variables into one OR gate (the first step of Williams' ACC0-SAT algorithm). For a list a of k bits, rs k a f fixes
  variables 0 … k−1 to a (as the constants AND() = true and OR() = false) and renames variable i ≥ k to i − k. The OR
  over all 2^k lists a (orRest k f) is satisfiable on the remaining variables exactly when f is satisfiable:
      sat_orRest   (∃ x false from k + n', evA x f = true) ↔ (∃ y false from n', evA y (orRest k f) = true)
  and it keeps the moduli (ModLe M), fan-in max(2^k, fanA f), depth ≤ dpA f + 2 and size
  ≤ 2^k (szA f + lvA f) + 1, with lvA f the number of variable leaves.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymModel

namespace LibAccRestrict
open Found.Pnp815 LibAccLayerC LibAccToLC LibAccToLCShape LibAccModelTr LibAccSymModel

/-- the constants: AND of nothing is true, OR of nothing is false. -/
def cst (b : Bool) : AF := match b with
  | true => .andG .nil
  | false => .orG .nil

/-- the assignment a on 0 … k−1 and y shifted by k above. -/
def join (a : List Bool) (y : Nat → Bool) (k : Nat) (i : Nat) : Bool :=
  match Nat.blt i k with
  | true => nthB a i
  | false => y (i - k)

mutual
def rs (k : Nat) (a : List Bool) : AF → AF
  | .var i => match Nat.blt i k with
    | true => cst (nthB a i)
    | false => .var (i - k)
  | .neg f => .neg (rs k a f)
  | .andG l => .andG (rsL k a l)
  | .orG l => .orG (rsL k a l)
  | .modG m l => .modG m (rsL k a l)
def rsL (k : Nat) (a : List Bool) : AFL → AFL
  | .nil => .nil
  | .cons f l => .cons (rs k a f) (rsL k a l)
end

mutual
/-- number of variable leaves. -/
def lvA : AF → Nat
  | .var _ => 1
  | .neg f => lvA f
  | .andG l => lvL l
  | .orG l => lvL l
  | .modG _ l => lvL l
def lvL : AFL → Nat
  | .nil => 0
  | .cons f l => lvA f + lvL l
end

section
variable (k : Nat) (a : List Bool) (y : Nat → Bool)

mutual
theorem ev_rs : ∀ f : AF, evA y (rs k a f) = evA (join a y k) f
  | .var i => by
    show evA y (match Nat.blt i k with | true => cst (nthB a i) | false => .var (i - k)) =
      (match Nat.blt i k with | true => nthB a i | false => y (i - k))
    cases Nat.blt i k with
    | true => cases nthB a i <;> rfl
    | false => rfl
  | .neg f => by
    show (!(evA y (rs k a f))) = !(evA (join a y k) f)
    rw [ev_rs f]
  | .andG l => all_rs l
  | .orG l => any_rs l
  | .modG m l => by
    show (match cntM y m (rsL k a l) with | 0 => false | _ + 1 => true) =
      (match cntM (join a y k) m l with | 0 => false | _ + 1 => true)
    rw [cnt_rs m l]
theorem all_rs : ∀ l : AFL, allA y (rsL k a l) = allA (join a y k) l
  | .nil => rfl
  | .cons f l => by
    show (evA y (rs k a f) && allA y (rsL k a l)) = (evA (join a y k) f && allA (join a y k) l)
    rw [ev_rs f, all_rs l]
theorem any_rs : ∀ l : AFL, anyA y (rsL k a l) = anyA (join a y k) l
  | .nil => rfl
  | .cons f l => by
    show (evA y (rs k a f) || anyA y (rsL k a l)) = (evA (join a y k) f || anyA (join a y k) l)
    rw [ev_rs f, any_rs l]
theorem cnt_rs (m : Nat) : ∀ l : AFL, cntM y m (rsL k a l) = cntM (join a y k) m l
  | .nil => rfl
  | .cons f l => by
    show (match evA y (rs k a f) with | true => wrapM m (cntM y m (rsL k a l) + 1) | false => cntM y m (rsL k a l)) =
      (match evA (join a y k) f with | true => wrapM m (cntM (join a y k) m l + 1) | false => cntM (join a y k) m l)
    rw [ev_rs f, cnt_rs m l]
end

end

section
variable (x x' : Nat → Bool) (hx : ∀ i, x i = x' i)
include hx

set_option linter.unusedSectionVars false in
mutual
/-- pointwise equal assignments give the same value. -/
theorem ev_congr : ∀ f : AF, evA x f = evA x' f
  | .var i => hx i
  | .neg f => by
    show (!(evA x f)) = !(evA x' f)
    rw [ev_congr f]
  | .andG l => all_congr l
  | .orG l => any_congr l
  | .modG m l => by
    show (match cntM x m l with | 0 => false | _ + 1 => true) = (match cntM x' m l with | 0 => false | _ + 1 => true)
    rw [cnt_congr m l]
theorem all_congr : ∀ l : AFL, allA x l = allA x' l
  | .nil => rfl
  | .cons f l => by
    show (evA x f && allA x l) = (evA x' f && allA x' l)
    rw [ev_congr f, all_congr l]
theorem any_congr : ∀ l : AFL, anyA x l = anyA x' l
  | .nil => rfl
  | .cons f l => by
    show (evA x f || anyA x l) = (evA x' f || anyA x' l)
    rw [ev_congr f, any_congr l]
theorem cnt_congr (m : Nat) : ∀ l : AFL, cntM x m l = cntM x' m l
  | .nil => rfl
  | .cons f l => by
    show (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l) =
      (match evA x' f with | true => wrapM m (cntM x' m l + 1) | false => cntM x' m l)
    rw [ev_congr f, cnt_congr m l]
end

end

/-- all lists of k bits. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => LibAccFqRounds.mapL (fun a => false :: a) (allBits k) ++ LibAccFqRounds.mapL (fun a => true :: a) (allBits k)

/-- a list of formulas as an AFL. -/
def toAFL : List AF → AFL
  | [] => .nil
  | f :: fs => .cons f (toAFL fs)

/-- the OR of the restrictions. -/
def orRest (k : Nat) (f : AF) : AF := .orG (toAFL (LibAccFqRounds.mapL (fun a => rs k a f) (allBits k)))

/-- the Boolean OR over a list. -/
def anyB (P : List Bool → Bool) : List (List Bool) → Bool
  | [] => false
  | a :: as => P a || anyB P as

theorem any_toAFL (y : Nat → Bool) (g : List Bool → AF) : ∀ as : List (List Bool),
    anyA y (toAFL (LibAccFqRounds.mapL g as)) = anyB (fun a => evA y (g a)) as
  | [] => rfl
  | a :: as => by
    show (evA y (g a) || anyA y (toAFL (LibAccFqRounds.mapL g as))) = (evA y (g a) || anyB (fun a => evA y (g a)) as)
    rw [any_toAFL y g as]

theorem anyB_app (P : List Bool → Bool) : ∀ as bs : List (List Bool), anyB P (as ++ bs) = (anyB P as || anyB P bs)
  | [], bs => by
    show anyB P bs = (false || anyB P bs)
    cases anyB P bs <;> rfl
  | a :: as, bs => by
    show (P a || anyB P (as ++ bs)) = ((P a || anyB P as) || anyB P bs)
    rw [anyB_app P as bs]; cases P a <;> rfl

theorem anyB_map (P : List Bool → Bool) (g : List Bool → List Bool) : ∀ as : List (List Bool),
    anyB P (LibAccFqRounds.mapL g as) = anyB (fun a => P (g a)) as
  | [] => rfl
  | a :: as => by
    show (P (g a) || anyB P (LibAccFqRounds.mapL g as)) = (P (g a) || anyB (fun a => P (g a)) as)
    rw [anyB_map P g as]

theorem or_true_l {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem or_true_r {a b : Bool} (h : b = true) : (a || b) = true := by rw [h]; cases a <;> rfl

/-- the OR over all k-bit lists is true iff P holds for one of length k. -/
theorem anyB_all (P : List Bool → Bool) : ∀ k, anyB P (allBits k) = true ↔ ∃ a, a.length = k ∧ P a = true
  | 0 => ⟨fun h => ⟨[], rfl, by
      have h' : (P [] || false) = true := h
      cases hp : P [] with
      | true => rfl
      | false => rw [hp] at h'; exact h'⟩,
    fun ⟨a, ha, hp⟩ => by
      match a, ha with
      | [], _ => exact or_true_l hp⟩
  | k + 1 => by
    show anyB P (LibAccFqRounds.mapL (fun a => false :: a) (allBits k) ++ LibAccFqRounds.mapL (fun a => true :: a) (allBits k)) = true ↔ _
    rw [anyB_app, anyB_map, anyB_map]
    have h0 := anyB_all (fun a => P (false :: a)) k
    have h1 := anyB_all (fun a => P (true :: a)) k
    constructor
    · intro h
      cases e : anyB (fun a => P (false :: a)) (allBits k) with
      | true => obtain ⟨a, ha, hp⟩ := h0.1 e; exact ⟨false :: a, congrArg (· + 1) ha, hp⟩
      | false =>
        rw [e] at h
        obtain ⟨a, ha, hp⟩ := h1.1 h; exact ⟨true :: a, congrArg (· + 1) ha, hp⟩
    · intro ⟨a, ha, hp⟩
      match a, ha, hp with
      | false :: a, ha, hp => exact or_true_l (h0.2 ⟨a, Nat.succ.inj ha, hp⟩)
      | true :: a, ha, hp => exact or_true_r (h1.2 ⟨a, Nat.succ.inj ha, hp⟩)

theorem ev_orRest (k : Nat) (f : AF) (y : Nat → Bool) :
    evA y (orRest k f) = true ↔ ∃ a, a.length = k ∧ evA (join a y k) f = true := by
  have e : evA y (orRest k f) = anyB (fun a => evA (join a y k) f) (allBits k) := by
    show anyA y (toAFL (LibAccFqRounds.mapL (fun a => rs k a f) (allBits k))) = _
    rw [any_toAFL]
    exact congrArg (fun P => anyB P (allBits k)) rfl |>.trans (by
      show anyB (fun a => evA y (rs k a f)) (allBits k) = anyB (fun a => evA (join a y k) f) (allBits k)
      exact anyB_congr _ _ (fun a => ev_rs k a y f) (allBits k))
  rw [e]; exact anyB_all _ k
where
  anyB_congr (P Q : List Bool → Bool) (h : ∀ a, P a = Q a) : ∀ as, anyB P as = anyB Q as
    | [] => rfl
    | a :: as => by
      show (P a || anyB P as) = (Q a || anyB Q as)
      rw [h a, anyB_congr P Q h as]

theorem add_sub_l : ∀ k c : Nat, (k + c) - k = c
  | 0, c => Nat.zero_add c
  | k + 1, c => by
    have e : k + 1 + c = (k + c) + 1 := by lib_nat
    rw [e, Nat.succ_sub_succ]; exact add_sub_l k c

theorem len_varsFrom (x : Nat → Bool) : ∀ k i, (varsFrom x i k).length = k
  | 0, _ => rfl
  | k + 1, i => congrArg (· + 1) (len_varsFrom x k (i + 1))

/-- **Satisfiability is kept.** -/
theorem sat_orRest (k n' : Nat) (f : AF) :
    (∃ x : Nat → Bool, (∀ i, k + n' ≤ i → x i = false) ∧ evA x f = true) ↔
    (∃ y : Nat → Bool, (∀ i, n' ≤ i → y i = false) ∧ evA y (orRest k f) = true) := by
  constructor
  · intro ⟨x, hx, hf⟩
    refine ⟨fun i => x (k + i), fun i hi => hx (k + i) (Nat.add_le_add_left hi k), (ev_orRest k f _).2
      ⟨varsFrom x 0 k, len_varsFrom x k 0, ?_⟩⟩
    refine (ev_congr _ _ (fun i => ?_) f).trans hf
    show (match Nat.blt i k with | true => nthB (varsFrom x 0 k) i | false => x (k + (i - k))) = x i
    cases h : Nat.blt i k with
    | true => exact (nthB_varsFrom x k 0 i (Nat.le_of_ble_eq_true h)).trans (congrArg x (Nat.zero_add i))
    | false =>
      obtain ⟨c, hc⟩ := Nat.le.dest (LibAccModelTr.ge_of_blt h)
      rw [← hc, add_sub_l]
  · intro ⟨y, hy, hf⟩
    obtain ⟨a, _, ha⟩ := (ev_orRest k f y).1 hf
    refine ⟨join a y k, fun i hi => ?_, ha⟩
    show (match Nat.blt i k with | true => nthB a i | false => y (i - k)) = false
    obtain ⟨c, hc⟩ := Nat.le.dest hi
    have hb : Nat.blt i k = false := by
      cases h : Nat.blt i k with
      | false => rfl
      | true =>
        exact absurd (Nat.le_of_ble_eq_true h) (fun h' => Nat.not_succ_le_self i
          (Nat.le_trans h' (Nat.le_trans (Nat.le_add_right k (n' + c)) (Nat.le_of_eq ((Nat.add_assoc k n' c).symm.trans hc)))))
    rw [hb]
    show y (i - k) = false
    rw [← hc, Nat.add_assoc, add_sub_l]
    exact hy (n' + c) (Nat.le_add_right n' c)

/-! ## Shape. -/

mutual
theorem mods_rs (k : Nat) (a : List Bool) (M : Nat) : ∀ f : AF, ModLe M f → ModLe M (rs k a f)
  | .var i, _ => by
    show ModLe M (match Nat.blt i k with | true => cst (nthB a i) | false => .var (i - k))
    cases Nat.blt i k with
    | true => cases nthB a i <;> exact trivial
    | false => trivial
  | .neg f, h => mods_rs k a M f h
  | .andG l, h => modsL_rs k a M l h
  | .orG l, h => modsL_rs k a M l h
  | .modG _ l, h => ⟨h.1, modsL_rs k a M l h.2⟩
theorem modsL_rs (k : Nat) (a : List Bool) (M : Nat) : ∀ l : AFL, ModLeL M l → ModLeL M (rsL k a l)
  | .nil, _ => trivial
  | .cons f l, h => ⟨mods_rs k a M f h.1, modsL_rs k a M l h.2⟩
end

mutual
theorem sz_rs (k : Nat) (a : List Bool) : ∀ f : AF, szA (rs k a f) ≤ szA f + lvA f
  | .var i => by
    show szA (match Nat.blt i k with | true => cst (nthB a i) | false => .var (i - k)) ≤ 0 + 1
    cases Nat.blt i k with
    | true => cases nthB a i <;> exact Nat.le_refl _
    | false => exact Nat.zero_le _
  | .neg f => by
    show szA (rs k a f) + 1 ≤ szA f + 1 + lvA f
    exact Nat.le_trans (Nat.succ_le_succ (sz_rs k a f)) (Nat.le_of_eq (by lib_nat))
  | .andG l => by
    show szL (rsL k a l) + 1 ≤ szL l + 1 + lvL l
    exact Nat.le_trans (Nat.succ_le_succ (szL_rs k a l)) (Nat.le_of_eq (by lib_nat))
  | .orG l => by
    show szL (rsL k a l) + 1 ≤ szL l + 1 + lvL l
    exact Nat.le_trans (Nat.succ_le_succ (szL_rs k a l)) (Nat.le_of_eq (by lib_nat))
  | .modG _ l => by
    show szL (rsL k a l) + 1 ≤ szL l + 1 + lvL l
    exact Nat.le_trans (Nat.succ_le_succ (szL_rs k a l)) (Nat.le_of_eq (by lib_nat))
theorem szL_rs (k : Nat) (a : List Bool) : ∀ l : AFL, szL (rsL k a l) ≤ szL l + lvL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show szA (rs k a f) + szL (rsL k a l) ≤ szA f + szL l + (lvA f + lvL l)
    exact Nat.le_trans (Nat.add_le_add (sz_rs k a f) (szL_rs k a l)) (Nat.le_of_eq (by lib_nat))
end

mutual
theorem dp_rs (k : Nat) (a : List Bool) : ∀ f : AF, dpA (rs k a f) ≤ dpA f + 1
  | .var i => by
    show dpA (match Nat.blt i k with | true => cst (nthB a i) | false => .var (i - k)) ≤ 0 + 1
    cases Nat.blt i k with
    | true => cases nthB a i <;> exact Nat.le_refl _
    | false => exact Nat.zero_le _
  | .neg f => dp_rs k a f
  | .andG l => Nat.succ_le_succ (dpL_rs k a l)
  | .orG l => Nat.succ_le_succ (dpL_rs k a l)
  | .modG _ l => Nat.succ_le_succ (dpL_rs k a l)
theorem dpL_rs (k : Nat) (a : List Bool) : ∀ l : AFL, dpL (rsL k a l) ≤ dpL l + 1
  | .nil => Nat.zero_le _
  | .cons f l => by
    show Nat.max (dpA (rs k a f)) (dpL (rsL k a l)) ≤ Nat.max (dpA f) (dpL l) + 1
    exact max_le' (Nat.le_trans (dp_rs k a f) (Nat.succ_le_succ (max_le_l _ _)))
      (Nat.le_trans (dpL_rs k a l) (Nat.succ_le_succ (max_le_r _ _)))
end

theorem len_rsL (k : Nat) (a : List Bool) : ∀ l : AFL, lenL (rsL k a l) = lenL l
  | .nil => rfl
  | .cons _ l => congrArg (· + 1) (len_rsL k a l)

mutual
theorem fan_rs (k : Nat) (a : List Bool) : ∀ f : AF, fanA (rs k a f) ≤ fanA f
  | .var i => by
    show fanA (match Nat.blt i k with | true => cst (nthB a i) | false => .var (i - k)) ≤ 0
    cases Nat.blt i k with
    | true => cases nthB a i <;> exact Nat.le_refl _
    | false => exact Nat.le_refl _
  | .neg f => fan_rs k a f
  | .andG l => by
    show Nat.max (lenL (rsL k a l)) (fanL (rsL k a l)) ≤ Nat.max (lenL l) (fanL l)
    rw [len_rsL]; exact max_le' (max_le_l _ _) (Nat.le_trans (fanL_rs k a l) (max_le_r _ _))
  | .orG l => by
    show Nat.max (lenL (rsL k a l)) (fanL (rsL k a l)) ≤ Nat.max (lenL l) (fanL l)
    rw [len_rsL]; exact max_le' (max_le_l _ _) (Nat.le_trans (fanL_rs k a l) (max_le_r _ _))
  | .modG _ l => by
    show Nat.max (lenL (rsL k a l)) (fanL (rsL k a l)) ≤ Nat.max (lenL l) (fanL l)
    rw [len_rsL]; exact max_le' (max_le_l _ _) (Nat.le_trans (fanL_rs k a l) (max_le_r _ _))
theorem fanL_rs (k : Nat) (a : List Bool) : ∀ l : AFL, fanL (rsL k a l) ≤ fanL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show Nat.max (fanA (rs k a f)) (fanL (rsL k a l)) ≤ Nat.max (fanA f) (fanL l)
    exact max_le' (Nat.le_trans (fan_rs k a f) (max_le_l _ _)) (Nat.le_trans (fanL_rs k a l) (max_le_r _ _))
end

theorem len_allBits : ∀ k, (allBits k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show (LibAccFqRounds.mapL _ (allBits k) ++ LibAccFqRounds.mapL _ (allBits k)).length = 2 ^ k * 2
    rw [LibAccSymClosedP.len_app'', lenMap, lenMap, len_allBits k]; generalize 2 ^ k = q; lib_nat
where
  lenMap {g : List Bool → List Bool} : ∀ as : List (List Bool), (LibAccFqRounds.mapL g as).length = as.length
    | [] => rfl
    | _ :: as => congrArg (· + 1) (lenMap as)

/-- the shape of orRest (as(gs) := one formula per k-bit list). -/
theorem shape_toAFL (k : Nat) (f : AF) (M S D F : Nat) (hM : ModLe M f) (hS : ∀ a, szA (rs k a f) ≤ S)
    (hD : ∀ a, dpA (rs k a f) ≤ D) (hF : ∀ a, fanA (rs k a f) ≤ F) : ∀ as : List (List Bool),
    ModLeL M (toAFL (LibAccFqRounds.mapL (fun a => rs k a f) as)) ∧
    szL (toAFL (LibAccFqRounds.mapL (fun a => rs k a f) as)) ≤ as.length * S ∧
    dpL (toAFL (LibAccFqRounds.mapL (fun a => rs k a f) as)) ≤ D ∧
    fanL (toAFL (LibAccFqRounds.mapL (fun a => rs k a f) as)) ≤ F ∧
    lenL (toAFL (LibAccFqRounds.mapL (fun a => rs k a f) as)) = as.length
  | [] => ⟨trivial, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl⟩
  | a :: as => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := shape_toAFL k f M S D F hM hS hD hF as
    refine ⟨⟨mods_rs k a M f hM, h1⟩, ?_, max_le' (hD a) h3, max_le' (hF a) h4, congrArg (· + 1) h5⟩
    show szA (rs k a f) + szL _ ≤ (as.length + 1) * S
    exact Nat.le_trans (Nat.add_le_add (hS a) h2) (Nat.le_of_eq (by generalize as.length = q; lib_nat))

/-- **The shape of the OR of restrictions.** -/
theorem orRest_shape (k : Nat) (f : AF) (M : Nat) (hM : ModLe M f) :
    ModLe M (orRest k f) ∧ szA (orRest k f) ≤ 2 ^ k * (szA f + lvA f) + 1 ∧
    dpA (orRest k f) ≤ dpA f + 2 ∧ fanA (orRest k f) ≤ Nat.max (2 ^ k) (fanA f) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := shape_toAFL k f M (szA f + lvA f) (dpA f + 1) (fanA f) hM (fun a => sz_rs k a f)
    (fun a => dp_rs k a f) (fun a => fan_rs k a f) (allBits k)
  rw [len_allBits] at h2 h5
  refine ⟨h1, Nat.succ_le_succ h2, Nat.succ_le_succ h3, ?_⟩
  show Nat.max (lenL _) (fanL _) ≤ _
  rw [h5]; exact max_le' (max_le_l _ _) (Nat.le_trans h4 (max_le_r _ _))

end LibAccRestrict

#print axioms LibAccRestrict.ev_rs
#print axioms LibAccRestrict.all_rs
#print axioms LibAccRestrict.any_rs
#print axioms LibAccRestrict.cnt_rs
#print axioms LibAccRestrict.ev_congr
#print axioms LibAccRestrict.all_congr
#print axioms LibAccRestrict.any_congr
#print axioms LibAccRestrict.cnt_congr
#print axioms LibAccRestrict.any_toAFL
#print axioms LibAccRestrict.anyB_app
#print axioms LibAccRestrict.anyB_map
#print axioms LibAccRestrict.or_true_l
#print axioms LibAccRestrict.or_true_r
#print axioms LibAccRestrict.anyB_all
#print axioms LibAccRestrict.ev_orRest
#print axioms LibAccRestrict.add_sub_l
#print axioms LibAccRestrict.len_varsFrom
#print axioms LibAccRestrict.sat_orRest
#print axioms LibAccRestrict.mods_rs
#print axioms LibAccRestrict.modsL_rs
#print axioms LibAccRestrict.sz_rs
#print axioms LibAccRestrict.szL_rs
#print axioms LibAccRestrict.dp_rs
#print axioms LibAccRestrict.dpL_rs
#print axioms LibAccRestrict.len_rsL
#print axioms LibAccRestrict.fan_rs
#print axioms LibAccRestrict.fanL_rs
#print axioms LibAccRestrict.len_allBits
#print axioms LibAccRestrict.shape_toAFL
#print axioms LibAccRestrict.orRest_shape
