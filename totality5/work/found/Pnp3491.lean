/-
  T330 piece 3491. found/Pnp3491 -- S5 link, part (3a): substitution of formulas for the variables of an ACC0 formula.
  substA s f puts the formula s i for each variable i of f. Its value is the value of f under the assignment
  i |-> evA x (s i) (ev_sub, with the counters of the modular gates, cnt_sub). Depth grows by at most D when every s i
  has depth at most D (dp_sub), the moduli bound is kept when every s i keeps it (mod_sub), and the code length at most
  doubles when every s i has code at most twice the code of var i (len_sub; len_enc: the code with a tail is the code
  plus the tail). cst b is the constant formula (and/or of no inputs) with value b, depth 1 and code length 4.
    * substA, substL, ev_sub, all_sub, any_sub, cnt_sub, dp_sub, dpL_sub, mod_sub, modL_sub, len_enc, lenL_enc, ln_var,
      ln_neg, ln_cons, len_sub, lenL_sub, cst, ev_cst, dp_cst, mod_cst, ln_cst.
  CIC dependence: none.
-/
import found.Pnp827
import found.Pnp2321
import lib.Semi
import found.Pnp379
import found.Pnp3490
namespace Found.Pnp3491
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA allA anyA cntM dpA dpL)
open Found.Pnp821 (encA encAL)
open Found.Pnp760 (unA)
open Found.Pnp827 (modLe modLeL)

mutual
def substA (s : Nat -> AF) : AF -> AF
  | .var i => s i
  | .neg f => .neg (substA s f)
  | .andG l => .andG (substL s l)
  | .orG l => .orG (substL s l)
  | .modG m l => .modG m (substL s l)
def substL (s : Nat -> AF) : AFL -> AFL
  | .nil => .nil
  | .cons f l => .cons (substA s f) (substL s l)
end

section
variable (x : Nat -> Bool) (s : Nat -> AF)

mutual
theorem ev_sub : forall f : AF, evA x (substA s f) = evA (fun i => evA x (s i)) f
  | .var _ => rfl
  | .neg f => congrArg not (ev_sub f)
  | .andG l => all_sub l
  | .orG l => any_sub l
  | .modG m l => by
    show (match cntM x m (substL s l) with | 0 => false | _ + 1 => true) =
      (match cntM (fun i => evA x (s i)) m l with | 0 => false | _ + 1 => true)
    rw [cnt_sub m l]
theorem all_sub : forall l : AFL, allA x (substL s l) = allA (fun i => evA x (s i)) l
  | .nil => rfl
  | .cons f l => by
    show (evA x (substA s f) && allA x (substL s l)) = (evA (fun i => evA x (s i)) f && allA (fun i => evA x (s i)) l)
    rw [ev_sub f, all_sub l]
theorem any_sub : forall l : AFL, anyA x (substL s l) = anyA (fun i => evA x (s i)) l
  | .nil => rfl
  | .cons f l => by
    show (evA x (substA s f) || anyA x (substL s l)) = (evA (fun i => evA x (s i)) f || anyA (fun i => evA x (s i)) l)
    rw [ev_sub f, any_sub l]
theorem cnt_sub (m : Nat) : forall l : AFL, cntM x m (substL s l) = cntM (fun i => evA x (s i)) m l
  | .nil => rfl
  | .cons f l => by
    show (match evA x (substA s f) with
        | true => Found.Pnp815.wrapM m (cntM x m (substL s l) + 1) | false => cntM x m (substL s l)) =
      (match evA (fun i => evA x (s i)) f with
        | true => Found.Pnp815.wrapM m (cntM (fun i => evA x (s i)) m l + 1) | false => cntM (fun i => evA x (s i)) m l)
    rw [ev_sub f, cnt_sub m l]
end
end

mutual
theorem dp_sub (s : Nat -> AF) (D : Nat) (hs : forall i, dpA (s i) <= D) : forall f : AF, dpA (substA s f) <= dpA f + D
  | .var i => Nat.le_trans (hs i) (Nat.le_add_left D 0)
  | .neg f => dp_sub s D hs f
  | .andG l => by
    show dpL (substL s l) + 1 <= dpL l + 1 + D
    rw [Found.Pnp3490.e2]; exact Nat.succ_le_succ (dpL_sub s D hs l)
  | .orG l => by
    show dpL (substL s l) + 1 <= dpL l + 1 + D
    rw [Found.Pnp3490.e2]; exact Nat.succ_le_succ (dpL_sub s D hs l)
  | .modG _ l => by
    show dpL (substL s l) + 1 <= dpL l + 1 + D
    rw [Found.Pnp3490.e2]; exact Nat.succ_le_succ (dpL_sub s D hs l)
theorem dpL_sub (s : Nat -> AF) (D : Nat) (hs : forall i, dpA (s i) <= D) : forall l : AFL, dpL (substL s l) <= dpL l + D
  | .nil => Nat.zero_le _
  | .cons f l => by
    show Nat.max (dpA (substA s f)) (dpL (substL s l)) <= Nat.max (dpA f) (dpL l) + D
    exact Found.Pnp379.max_le' _ _ _ (Nat.le_trans (dp_sub s D hs f) (Nat.add_le_add_right (Found.Pnp379.le_max_l _ _) D))
      (Nat.le_trans (dpL_sub s D hs l) (Nat.add_le_add_right (Found.Pnp379.le_max_r _ _) D))
end

mutual
theorem mod_sub (M : Nat) (s : Nat -> AF) (hs : forall i, modLe M (s i)) : forall f : AF, modLe M f -> modLe M (substA s f)
  | .var i, _ => hs i
  | .neg f, h => mod_sub M s hs f h
  | .andG l, h => modL_sub M s hs l h
  | .orG l, h => modL_sub M s hs l h
  | .modG _ l, h => ⟨h.1, modL_sub M s hs l h.2⟩
theorem modL_sub (M : Nat) (s : Nat -> AF) (hs : forall i, modLe M (s i)) : forall l : AFL, modLeL M l -> modLeL M (substL s l)
  | .nil, _ => True.intro
  | .cons f l, h => ⟨mod_sub M s hs f h.1, modL_sub M s hs l h.2⟩
end

theorem a2 (a c : Nat) : a + 1 + 1 + c = (a + c) + 1 + 1 := by lib_nat
theorem a3 (a c : Nat) : a + 1 + 1 + 1 + c = (a + c) + 1 + 1 + 1 := by lib_nat
theorem a4 (r m c : Nat) : r + m + 1 + 1 + 1 + c = (r + c) + m + 1 + 1 + 1 := by lib_nat

mutual
theorem len_enc : forall (f : AF) (r : List Bool), (encA f r).length = (encA f []).length + r.length
  | .var i, r => by
    show (unA i r).length + 1 + 1 = (unA i []).length + 1 + 1 + r.length
    rw [Found.Pnp2321.len_unA_eq, Found.Pnp2321.len_unA_eq]
    show r.length + i + 1 + 1 + 1 = 0 + i + 1 + 1 + 1 + r.length
    lib_nat
  | .neg f, r => by
    show (encA f r).length + 1 + 1 = (encA f []).length + 1 + 1 + r.length
    rw [len_enc f r, a2]
  | .andG l, r => by
    show (encAL l r).length + 1 + 1 + 1 = (encAL l []).length + 1 + 1 + 1 + r.length
    rw [lenL_enc l r, a3]
  | .orG l, r => by
    show (encAL l r).length + 1 + 1 + 1 = (encAL l []).length + 1 + 1 + 1 + r.length
    rw [lenL_enc l r, a3]
  | .modG m l, r => by
    show (unA m (encAL l r)).length + 1 + 1 = (unA m (encAL l [])).length + 1 + 1 + r.length
    rw [Found.Pnp2321.len_unA_eq, Found.Pnp2321.len_unA_eq, lenL_enc l r]
    show (encAL l []).length + r.length + m + 1 + 1 + 1 = (encAL l []).length + m + 1 + 1 + 1 + r.length
    rw [a4]
theorem lenL_enc : forall (l : AFL) (r : List Bool), (encAL l r).length = (encAL l []).length + r.length
  | .nil, r => by
    show r.length + 1 = 0 + 1 + r.length
    lib_nat
  | .cons f l, r => by
    show (encA f (encAL l r)).length + 1 = (encA f (encAL l [])).length + 1 + r.length
    rw [len_enc f (encAL l r), len_enc f (encAL l []), lenL_enc l r]
    lib_nat
end

theorem ln_var (i : Nat) : (encA (.var i) []).length = i + 3 := by
  show (unA i []).length + 1 + 1 = i + 3
  rw [Found.Pnp2321.len_unA_eq]
  show 0 + i + 1 + 1 + 1 = i + 3
  lib_nat

theorem ln_neg (f : AF) : (encA (.neg f) []).length = (encA f []).length + 2 := rfl

theorem ln_cons (f : AF) (l : AFL) : (encAL (.cons f l) []).length = (encA f []).length + (encAL l []).length + 1 := by
  show (encA f (encAL l [])).length + 1 = _
  rw [len_enc f (encAL l [])]

theorem b1 (a b k : Nat) (h : a <= 2 * b) : a + k <= 2 * (b + k) :=
  Nat.le_trans (Nat.add_le_add h (Nat.le_add_left k k)) (Nat.le_of_eq (by lib_nat))

theorem b2 (a b c d : Nat) (h1 : a <= 2 * c) (h2 : b <= 2 * d) : a + b + 1 <= 2 * (c + d + 1) :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h1 h2) 1) (Nat.le_trans (Nat.le_succ_of_le (Nat.le_refl _))
    (Nat.le_of_eq (by lib_nat)))

mutual
theorem len_sub (s : Nat -> AF) (hs : forall i, (encA (s i) []).length <= 2 * (encA (.var i) []).length) :
    forall f : AF, (encA (substA s f) []).length <= 2 * (encA f []).length
  | .var i => hs i
  | .neg f => b1 _ _ 2 (len_sub s hs f)
  | .andG l => by
    show (encAL (substL s l) []).length + 1 + 1 + 1 <= 2 * ((encAL l []).length + 1 + 1 + 1)
    exact b1 _ _ 3 (lenL_sub s hs l)
  | .orG l => by
    show (encAL (substL s l) []).length + 1 + 1 + 1 <= 2 * ((encAL l []).length + 1 + 1 + 1)
    exact b1 _ _ 3 (lenL_sub s hs l)
  | .modG m l => by
    show (unA m (encAL (substL s l) [])).length + 1 + 1 <= 2 * ((unA m (encAL l [])).length + 1 + 1)
    rw [Found.Pnp2321.len_unA_eq, Found.Pnp2321.len_unA_eq]
    show (encAL (substL s l) []).length + (m + 1 + 1 + 1) <= 2 * ((encAL l []).length + (m + 1 + 1 + 1))
    exact b1 _ _ _ (lenL_sub s hs l)
theorem lenL_sub (s : Nat -> AF) (hs : forall i, (encA (s i) []).length <= 2 * (encA (.var i) []).length) :
    forall l : AFL, (encAL (substL s l) []).length <= 2 * (encAL l []).length
  | .nil => Nat.le_succ_of_le (Nat.le_refl 1)
  | .cons f l => by
    show (encAL (.cons (substA s f) (substL s l)) []).length <= 2 * (encAL (.cons f l) []).length
    rw [ln_cons, ln_cons]
    exact b2 _ _ _ _ (len_sub s hs f) (lenL_sub s hs l)
end

/-- the constant formula with value b. -/
def cst : Bool -> AF
  | true => .andG .nil
  | false => .orG .nil

theorem ev_cst (x : Nat -> Bool) : forall b : Bool, evA x (cst b) = b
  | true => rfl
  | false => rfl

theorem dp_cst : forall b : Bool, dpA (cst b) = 1
  | true => rfl
  | false => rfl

theorem mod_cst (M : Nat) : forall b : Bool, modLe M (cst b)
  | true => True.intro
  | false => True.intro

theorem ln_cst : forall b : Bool, (encA (cst b) []).length = 4
  | true => rfl
  | false => rfl

end Found.Pnp3491

#print axioms Found.Pnp3491.ev_sub
#print axioms Found.Pnp3491.all_sub
#print axioms Found.Pnp3491.any_sub
#print axioms Found.Pnp3491.cnt_sub
#print axioms Found.Pnp3491.dp_sub
#print axioms Found.Pnp3491.dpL_sub
#print axioms Found.Pnp3491.mod_sub
#print axioms Found.Pnp3491.modL_sub
#print axioms Found.Pnp3491.a2
#print axioms Found.Pnp3491.a3
#print axioms Found.Pnp3491.a4
#print axioms Found.Pnp3491.len_enc
#print axioms Found.Pnp3491.lenL_enc
#print axioms Found.Pnp3491.ln_var
#print axioms Found.Pnp3491.ln_neg
#print axioms Found.Pnp3491.ln_cons
#print axioms Found.Pnp3491.b1
#print axioms Found.Pnp3491.b2
#print axioms Found.Pnp3491.len_sub
#print axioms Found.Pnp3491.lenL_sub
#print axioms Found.Pnp3491.ev_cst
#print axioms Found.Pnp3491.dp_cst
#print axioms Found.Pnp3491.mod_cst
#print axioms Found.Pnp3491.ln_cst
