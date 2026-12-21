/-
  lib/acc/AccClampV.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: clamping the variables of a
  formula. clampV V f substitutes the constant false for every variable with index ≥ V (subA with sgV V). On
  words of length ≤ V it has the same value (ev_clamp); it has variables below V (varB_clamp), MOD moduli as before
  (mods_clamp), size at most szA f + lvA f (sz_clamp), depth at most dpA f + 1 (dp_clamp) and at most lvA f leaves
  (lv_clamp). On the cube of m-bit words the table is unchanged (tab_clamp), so a formula tabulating y0 can be
  replaced by one with variables below m, as len_encAP needs.
    sgV, projB_ge, ev_sgV, ev_clamp, mods_sub, modsL_sub, varB_sub, varBL_sub, dp_sub, dpL_sub, lv_sub, lvL_sub,
    lv_eq, lvL_eq, varB_clamp, mods_clamp, sz_clamp, dp_clamp, lv_clamp, allLen, allLen_app, allLen_consL,
    allLen_cube, mapL_congrP, tab_clamp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEncLenA

namespace LibAccClampV
open Found.Pnp815 LibAccEwAF2 LibAccEwDegOps LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccAFCode LibAccModelTr
open LibAccAFSubst LibAccRestrict LibAccEncLenA LibAccToLC

def sgV (V : Nat) (i : Nat) : AF := match Nat.blt i V with
  | true => .var i
  | false => cst false

def clampV (V : Nat) (f : AF) : AF := subA (sgV V) f

theorem projB_ge : ∀ (i : Nat) (y : List Bool), y.length ≤ i → projB i y = false
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, _ :: y, h => projB_ge i y (Nat.le_of_succ_le_succ h)

theorem ev_sgV (V : Nat) (y : List Bool) (hy : y.length ≤ V) (i : Nat) : evA (asgB y) (sgV V i) = asgB y i := by
  unfold sgV
  cases hb : Nat.blt i V with
  | true => rfl
  | false =>
    show false = projB i y
    cases Nat.decLt i V with
    | isTrue hl =>
      have : Nat.blt i V = true := ble_of_le (i + 1) V hl
      rw [hb] at this; exact nomatch this
    | isFalse hl => exact (projB_ge i y (Nat.le_trans hy (Nat.ge_of_not_lt hl))).symm

theorem ev_clamp (V : Nat) (y : List Bool) (hy : y.length ≤ V) (f : AF) : evA (asgB y) (clampV V f) = evA (asgB y) f := by
  unfold clampV
  rw [ev_sub]
  exact LibAccRestrict.ev_congr _ _ (fun i => ev_sgV V y hy i) f

section
variable (σ : Nat → AF)

mutual
theorem mods_sub (M : Nat) (hσ : ∀ i, ModLe M (σ i)) : ∀ f : AF, ModLe M f → ModLe M (subA σ f)
  | .var i, _ => hσ i
  | .neg f, h => mods_sub M hσ f h
  | .andG l, h => modsL_sub M hσ l h
  | .orG l, h => modsL_sub M hσ l h
  | .modG _ l, h => ⟨h.1, modsL_sub M hσ l h.2⟩
theorem modsL_sub (M : Nat) (hσ : ∀ i, ModLe M (σ i)) : ∀ l : AFL, ModLeL M l → ModLeL M (subL σ l)
  | .nil, _ => trivial
  | .cons f l, h => ⟨mods_sub M hσ f h.1, modsL_sub M hσ l h.2⟩
end

mutual
theorem varB_sub (V : Nat) (hσ : ∀ i, VarB V (σ i)) : ∀ f : AF, VarB V (subA σ f)
  | .var i => hσ i
  | .neg f => varB_sub V hσ f
  | .andG l => varBL_sub V hσ l
  | .orG l => varBL_sub V hσ l
  | .modG _ l => varBL_sub V hσ l
theorem varBL_sub (V : Nat) (hσ : ∀ i, VarB V (σ i)) : ∀ l : AFL, VarBL V (subL σ l)
  | .nil => trivial
  | .cons f l => ⟨varB_sub V hσ f, varBL_sub V hσ l⟩
end

mutual
theorem dp_sub (hσ : ∀ i, dpA (σ i) ≤ 1) : ∀ f : AF, dpA (subA σ f) ≤ dpA f + 1
  | .var i => hσ i
  | .neg f => dp_sub hσ f
  | .andG l => Nat.succ_le_succ (dpL_sub hσ l)
  | .orG l => Nat.succ_le_succ (dpL_sub hσ l)
  | .modG _ l => Nat.succ_le_succ (dpL_sub hσ l)
theorem dpL_sub (hσ : ∀ i, dpA (σ i) ≤ 1) : ∀ l : AFL, dpL (subL σ l) ≤ dpL l + 1
  | .nil => Nat.zero_le _
  | .cons f l => by
    show Nat.max (dpA (subA σ f)) (dpL (subL σ l)) ≤ Nat.max (dpA f) (dpL l) + 1
    exact max_le' (Nat.le_trans (dp_sub hσ f) (Nat.succ_le_succ (max_le_l _ _)))
      (Nat.le_trans (dpL_sub hσ l) (Nat.succ_le_succ (max_le_r _ _)))
end

mutual
theorem lv_sub (hσ : ∀ i, LibAccRestrict.lvA (σ i) ≤ 1) :
    ∀ f : AF, LibAccRestrict.lvA (subA σ f) ≤ LibAccRestrict.lvA f
  | .var i => hσ i
  | .neg f => lv_sub hσ f
  | .andG l => lvL_sub hσ l
  | .orG l => lvL_sub hσ l
  | .modG _ l => lvL_sub hσ l
theorem lvL_sub (hσ : ∀ i, LibAccRestrict.lvA (σ i) ≤ 1) :
    ∀ l : AFL, LibAccRestrict.lvL (subL σ l) ≤ LibAccRestrict.lvL l
  | .nil => Nat.zero_le _
  | .cons f l => Nat.add_le_add (lv_sub hσ f) (lvL_sub hσ l)
end

end

mutual
theorem lv_eq : ∀ f : AF, LibAccAFSubst.lvA f = LibAccRestrict.lvA f
  | .var _ => rfl
  | .neg f => lv_eq f
  | .andG l => lvL_eq l
  | .orG l => lvL_eq l
  | .modG _ l => lvL_eq l
theorem lvL_eq : ∀ l : AFL, LibAccAFSubst.lvL l = LibAccRestrict.lvL l
  | .nil => rfl
  | .cons f l => by
    show LibAccAFSubst.lvA f + LibAccAFSubst.lvL l = LibAccRestrict.lvA f + LibAccRestrict.lvL l
    rw [lv_eq f, lvL_eq l]
end

theorem varB_clamp (V : Nat) (f : AF) : VarB V (clampV V f) :=
  varB_sub (sgV V) V (fun i => by
    unfold sgV
    cases hb : Nat.blt i V with
    | true => exact Nat.le_of_ble_eq_true hb
    | false => exact varB_cst V false) f

theorem mods_clamp (V M : Nat) (f : AF) (h : ModLe M f) : ModLe M (clampV V f) :=
  mods_sub (sgV V) M (fun i => by
    unfold sgV
    cases Nat.blt i V with
    | true => exact trivial
    | false => exact trivial) f h

theorem sz_clamp (V : Nat) (f : AF) : szA (clampV V f) ≤ szA f + LibAccRestrict.lvA f := by
  have h := sz_sub (sgV V) 1 (fun i => by
    unfold sgV
    cases Nat.blt i V with
    | true => exact Nat.zero_le _
    | false => exact Nat.le_refl _) f
  rw [Nat.mul_one, lv_eq] at h
  exact h

theorem dp_clamp (V : Nat) (f : AF) : dpA (clampV V f) ≤ dpA f + 1 :=
  dp_sub (sgV V) (fun i => by
    unfold sgV
    cases Nat.blt i V with
    | true => exact Nat.zero_le _
    | false => exact Nat.le_refl _) f

theorem lv_clamp (V : Nat) (f : AF) : LibAccRestrict.lvA (clampV V f) ≤ LibAccRestrict.lvA f :=
  lv_sub (sgV V) (fun i => by
    unfold sgV
    cases Nat.blt i V with
    | true => exact Nat.le_refl _
    | false => exact Nat.zero_le _) f

def allLen (m : Nat) : List (List Bool) → Prop
  | [] => True
  | a :: l => a.length = m ∧ allLen m l

theorem allLen_app (m : Nat) : ∀ A B : List (List Bool), allLen m A → allLen m B → allLen m (A ++ B)
  | [], _, _, hB => hB
  | _ :: A, B, hA, hB => ⟨hA.1, allLen_app m A B hA.2 hB⟩

theorem allLen_consL (m : Nat) (b : Bool) : ∀ A : List (List Bool), allLen m A → allLen (m + 1) (consL b A)
  | [], _ => trivial
  | _ :: A, h => ⟨congrArg Nat.succ h.1, allLen_consL m b A h.2⟩

theorem allLen_cube : ∀ m : Nat, allLen m (cube m)
  | 0 => ⟨rfl, trivial⟩
  | m + 1 => allLen_app (m + 1) _ _ (allLen_consL m false _ (allLen_cube m)) (allLen_consL m true _ (allLen_cube m))

theorem mapL_congrP {B : Type} (m : Nat) (g g' : List Bool → B) (h : ∀ a : List Bool, a.length = m → g a = g' a) :
    ∀ l : List (List Bool), allLen m l → mapL g l = mapL g' l
  | [], _ => rfl
  | a :: l, hl => by
    show g a :: mapL g l = g' a :: mapL g' l
    rw [h a hl.1, mapL_congrP m g g' h l hl.2]

/-- **Clamping at m does not change the table on m-bit words.** -/
theorem tab_clamp (m : Nat) (g : AF) : tabA m (clampV m g) = tabA m g :=
  mapL_congrP m _ _ (fun y hy => ev_clamp m y (Nat.le_of_eq hy) g) (cube m) (allLen_cube m)

end LibAccClampV

#print axioms LibAccClampV.projB_ge
#print axioms LibAccClampV.ev_sgV
#print axioms LibAccClampV.ev_clamp
#print axioms LibAccClampV.mods_sub
#print axioms LibAccClampV.modsL_sub
#print axioms LibAccClampV.varB_sub
#print axioms LibAccClampV.varBL_sub
#print axioms LibAccClampV.dp_sub
#print axioms LibAccClampV.dpL_sub
#print axioms LibAccClampV.lv_sub
#print axioms LibAccClampV.lvL_sub
#print axioms LibAccClampV.lv_eq
#print axioms LibAccClampV.lvL_eq
#print axioms LibAccClampV.varB_clamp
#print axioms LibAccClampV.mods_clamp
#print axioms LibAccClampV.sz_clamp
#print axioms LibAccClampV.dp_clamp
#print axioms LibAccClampV.lv_clamp
#print axioms LibAccClampV.allLen_app
#print axioms LibAccClampV.allLen_consL
#print axioms LibAccClampV.allLen_cube
#print axioms LibAccClampV.mapL_congrP
#print axioms LibAccClampV.tab_clamp
