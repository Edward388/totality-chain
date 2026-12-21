/-
  lib/acc/AccEncLenA.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the size conditions of the
  easy-witness frame (Found.Pnp824.EasyAcc: mz f < F and |encA f []| ≤ B). unAP, encAP, encALP, mzP, mzLP are
  copies of Found.Pnp760.unA, Found.Pnp821.encA, encAL, mz, mzL. mz_sz: mzP f + 1 ≤ 2 (szA f + lvA f). len_encAP:
  for a formula with variables below V and MOD moduli ≤ M, and V + M + 5 ≤ c, |encAP f r| + 1 ≤ |r| + c (mzP f + 1).
  varB_rs: a restriction rs k a of a formula with variables below k + V has variables below V.
    unAP, encAP, encALP, mzP, mzLP, len_unAP, mz_sz, mzL_sz, le_comb, len_encAP, len_encALP, ble_of_le, varB_cst, lt_sub,
    varB_rs, varBL_rs
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTabP

namespace LibAccEncLenA
open Found.Pnp815 LibAccAFCode LibAccModelTr LibAccRestrict LibAccLayerC LibAccToLC

def unAP : Nat → List Bool → List Bool
  | 0, r => false :: r
  | i + 1, r => true :: unAP i r

mutual
def encAP : AF → List Bool → List Bool
  | .var i, r => false :: false :: unAP i r
  | .neg f, r => false :: true :: encAP f r
  | .andG l, r => true :: false :: false :: encALP l r
  | .orG l, r => true :: false :: true :: encALP l r
  | .modG m l, r => true :: true :: unAP m (encALP l r)
def encALP : AFL → List Bool → List Bool
  | .nil, r => false :: r
  | .cons f l, r => true :: encAP f (encALP l r)
end

mutual
def mzP : AF → Nat
  | .var _ => 0
  | .neg f => mzP f + 1
  | .andG l => mzLP l + 1
  | .orG l => mzLP l + 1
  | .modG _ l => mzLP l + 1
def mzLP : AFL → Nat
  | .nil => 0
  | .cons f l => mzP f + mzLP l + 1
end

theorem len_unAP : ∀ (i : Nat) (r : List Bool), (unAP i r).length = i + 1 + r.length
  | 0, r => by show r.length + 1 = 0 + 1 + r.length; generalize r.length = a; lib_nat
  | i + 1, r => by
    show (unAP i r).length + 1 = i + 1 + 1 + r.length
    rw [len_unAP i r]; generalize r.length = a; lib_nat

mutual
theorem mz_sz : ∀ f : AF, mzP f + 1 ≤ 2 * (szA f + lvA f)
  | .var _ => by show 1 ≤ 2 * (0 + 1); decide
  | .neg f => by
    have h := mz_sz f
    show mzP f + 1 + 1 ≤ 2 * (szA f + 1 + lvA f)
    have e : 2 * (szA f + 1 + lvA f) = 2 * (szA f + lvA f) + 2 := by
      generalize szA f = a; generalize lvA f = b; lib_nat
    rw [e]; exact Nat.le_trans (Nat.add_le_add_right h 1) (Nat.add_le_add_left (by decide) _)
  | .andG l => by
    have h := mzL_sz l
    show mzLP l + 1 + 1 ≤ 2 * (szL l + 1 + lvL l)
    have e : 2 * (szL l + 1 + lvL l) = 2 * (szL l + lvL l) + 2 := by
      generalize szL l = a; generalize lvL l = b; lib_nat
    rw [e]; exact Nat.add_le_add_right h 2
  | .orG l => by
    have h := mzL_sz l
    show mzLP l + 1 + 1 ≤ 2 * (szL l + 1 + lvL l)
    have e : 2 * (szL l + 1 + lvL l) = 2 * (szL l + lvL l) + 2 := by
      generalize szL l = a; generalize lvL l = b; lib_nat
    rw [e]; exact Nat.add_le_add_right h 2
  | .modG _ l => by
    have h := mzL_sz l
    show mzLP l + 1 + 1 ≤ 2 * (szL l + 1 + lvL l)
    have e : 2 * (szL l + 1 + lvL l) = 2 * (szL l + lvL l) + 2 := by
      generalize szL l = a; generalize lvL l = b; lib_nat
    rw [e]; exact Nat.add_le_add_right h 2
theorem mzL_sz : ∀ l : AFL, mzLP l ≤ 2 * (szL l + lvL l)
  | .nil => Nat.zero_le _
  | .cons f l => by
    have h1 := mz_sz f
    have h2 := mzL_sz l
    show mzP f + mzLP l + 1 ≤ 2 * (szA f + szL l + (lvA f + lvL l))
    have e : 2 * (szA f + szL l + (lvA f + lvL l)) = 2 * (szA f + lvA f) + 2 * (szL l + lvL l) := by
      generalize szA f = a; generalize szL l = b; generalize lvA f = c; generalize lvL l = d; lib_nat
    have e2 : mzP f + mzLP l + 1 = (mzP f + 1) + mzLP l := by
      generalize mzP f = a; generalize mzLP l = b; lib_nat
    rw [e, e2]; exact Nat.add_le_add h1 h2
end

theorem le_comb {a b x y L R : Nat} (h1 : a ≤ x) (h2 : b ≤ y) (hL : L = a + b) (hR : R = x + y) : L ≤ R := by
  rw [hL, hR]; exact Nat.add_le_add h1 h2

mutual
theorem len_encAP (V M c : Nat) (hc : V + M + 5 ≤ c) :
    ∀ f : AF, VarB V f → ModLe M f → ∀ r : List Bool, (encAP f r).length + 1 ≤ r.length + c * (mzP f + 1)
  | .var i, hv, _, r => by
    show (unAP i r).length + 1 + 1 + 1 ≤ r.length + c * (0 + 1)
    rw [len_unAP]
    match Nat.le.dest hc with
    | ⟨w, hw⟩ =>
      subst hw
      have hi : i + 4 ≤ (V + 3) + (M + 2 + w) := Nat.le_trans (Nat.add_le_add_right (show i + 1 ≤ V from hv) 3)
        (Nat.le_add_right _ _)
      exact le_comb (Nat.le_refl r.length) hi (by generalize r.length = a; lib_nat) (by generalize r.length = a; lib_nat)
  | .neg f, hv, hm, r => by
    have h := len_encAP V M c hc f hv hm r
    show (encAP f r).length + 1 + 1 + 1 ≤ r.length + c * (mzP f + 1 + 1)
    match Nat.le.dest hc with
    | ⟨w, hw⟩ =>
      subst hw
      exact le_comb h (show 2 ≤ 2 + (V + M + 3 + w) from Nat.le_add_right 2 _)
        (by generalize (encAP f r).length = a; lib_nat)
        (by generalize r.length = a; generalize mzP f = b; lib_nat)
  | .andG l, hv, hm, r => by
    have h := len_encALP V M c hc l hv hm r
    show (encALP l r).length + 1 + 1 + 1 + 1 ≤ r.length + c * (mzLP l + 1 + 1)
    match Nat.le.dest hc with
    | ⟨w, hw⟩ =>
      subst hw
      exact le_comb h (show 4 ≤ 4 + (2 * V + 2 * M + 5 + 2 * w) from Nat.le_add_right 4 _)
        (by generalize (encALP l r).length = a; lib_nat)
        (by generalize r.length = a; generalize mzLP l = b; lib_nat)
  | .orG l, hv, hm, r => by
    have h := len_encALP V M c hc l hv hm r
    show (encALP l r).length + 1 + 1 + 1 + 1 ≤ r.length + c * (mzLP l + 1 + 1)
    match Nat.le.dest hc with
    | ⟨w, hw⟩ =>
      subst hw
      exact le_comb h (show 4 ≤ 4 + (2 * V + 2 * M + 5 + 2 * w) from Nat.le_add_right 4 _)
        (by generalize (encALP l r).length = a; lib_nat)
        (by generalize r.length = a; generalize mzLP l = b; lib_nat)
  | .modG m l, hv, hm, r => by
    have h := len_encALP V M c hc l hv hm.2 r
    show (unAP m (encALP l r)).length + 1 + 1 + 1 ≤ r.length + c * (mzLP l + 1 + 1)
    rw [len_unAP]
    match Nat.le.dest hc with
    | ⟨w, hw⟩ =>
      subst hw
      have h4 : m + 4 ≤ (M + 4) + (2 * V + M + 5 + 2 * w) :=
        Nat.le_trans (Nat.add_le_add_right hm.1 4) (Nat.le_add_right _ _)
      exact le_comb h h4
        (by generalize (encALP l r).length = a; lib_nat)
        (by generalize r.length = a; generalize mzLP l = b; lib_nat)
theorem len_encALP (V M c : Nat) (hc : V + M + 5 ≤ c) :
    ∀ l : AFL, VarBL V l → ModLeL M l → ∀ r : List Bool, (encALP l r).length ≤ r.length + c * mzLP l + 1
  | .nil, _, _, r => by
    show r.length + 1 ≤ r.length + c * 0 + 1
    rw [Nat.mul_zero]; exact Nat.le_refl _
  | .cons f l, hv, hm, r => by
    have h1 := len_encAP V M c hc f hv.1 hm.1 (encALP l r)
    have h2 := len_encALP V M c hc l hv.2 hm.2 r
    show (encAP f (encALP l r)).length + 1 ≤ r.length + c * (mzP f + mzLP l + 1) + 1
    have e : r.length + c * (mzP f + mzLP l + 1) + 1 = (r.length + c * mzLP l + 1) + c * (mzP f + 1) := by
      generalize r.length = a; generalize mzP f = b; generalize mzLP l = d; lib_nat
    rw [e]
    exact Nat.le_trans h1 (Nat.add_le_add_right h2 _)
end

theorem ble_of_le : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => ble_of_le a b (Nat.le_of_succ_le_succ h)

theorem varB_cst (V : Nat) (b : Bool) : VarB V (cst b) := by cases b <;> exact trivial

theorem lt_sub : ∀ (k i V : Nat), k ≤ i → i < k + V → i - k < V
  | 0, i, V, _, h => by rw [Nat.zero_add] at h; exact h
  | k + 1, 0, _, hk, _ => absurd hk (Nat.not_succ_le_zero _)
  | k + 1, i + 1, V, hk, h => by
    rw [Nat.succ_sub_succ]
    exact lt_sub k i V (Nat.le_of_succ_le_succ hk) (Nat.lt_of_succ_lt_succ (by
      have e : k + 1 + V = (k + V) + 1 := by lib_nat
      rw [e] at h; exact h))

mutual
theorem varB_rs (k V : Nat) (a : List Bool) : ∀ f : AF, VarB (k + V) f → VarB V (rs k a f)
  | .var i, h => by
    show VarB V (match Nat.blt i k with | true => cst (nthB a i) | false => .var (i - k))
    cases hb : Nat.blt i k with
    | true => exact varB_cst V _
    | false =>
      show i - k < V
      cases Nat.decLt i k with
      | isTrue hl =>
        have : Nat.blt i k = true := ble_of_le (i + 1) k hl
        rw [hb] at this; exact nomatch this
      | isFalse hl => exact lt_sub k i V (Nat.ge_of_not_lt hl) h
  | .neg f, h => varB_rs k V a f h
  | .andG l, h => varBL_rs k V a l h
  | .orG l, h => varBL_rs k V a l h
  | .modG _ l, h => varBL_rs k V a l h
theorem varBL_rs (k V : Nat) (a : List Bool) : ∀ l : AFL, VarBL (k + V) l → VarBL V (rsL k a l)
  | .nil, _ => trivial
  | .cons f l, h => ⟨varB_rs k V a f h.1, varBL_rs k V a l h.2⟩
end

end LibAccEncLenA

#print axioms LibAccEncLenA.len_unAP
#print axioms LibAccEncLenA.mz_sz
#print axioms LibAccEncLenA.mzL_sz
#print axioms LibAccEncLenA.le_comb
#print axioms LibAccEncLenA.len_encAP
#print axioms LibAccEncLenA.len_encALP
#print axioms LibAccEncLenA.ble_of_le
#print axioms LibAccEncLenA.varB_cst
#print axioms LibAccEncLenA.lt_sub
#print axioms LibAccEncLenA.varB_rs
#print axioms LibAccEncLenA.varBL_rs
