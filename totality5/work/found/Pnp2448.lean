/-
  T330 piece 2448. found/Pnp2448 -- closure of InAccD under fixing a prefix and under complement (M8, collapse
  step 1).

  acc_prefix: if L is in InAccD and pre n is a bit string of length at most pe q n, then x |-> L (pre |x| ++ x) is in
  InAccD. The formula for length n is the length-(|pre n| + n) formula of L with variable i replaced by the constant
  bit i of pre n for i < |pre n| and by variable i - |pre n| above (sgP, LibAccCompose.substA). Constants are AND / OR
  of nothing, so the depth grows by one, the moduli stay, and the code at most doubles (len_sub: every variable code
  i + 3 becomes a code of length at most i + 4). acc_neg: complements stay in InAccD (one NOT gate).
    * cst, ev_cst, sgP, ev_sgP, dp_sgP, mod_sgP, oa_sgP, lenA, lenL, len_sub, lenL_sub, acc_prefix, acc_neg.
  CIC dependence: none.
-/
import found.Pnp2329
import found.Pnp2298
import found.Pnp2321
import found.Pnp2398
import lib.acc.AccCompose

namespace Found.Pnp2448

set_option autoImplicit false

open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Pnp815 (AF AFL evA dpA dpL)
open Found.Pnp821 (encA encAL)
open Found.Pnp760 (unA)
open Found.Pnp191 (asg)
open Found.Pnp827 (modLe)
open Found.Pnp2329 (InAccD)
open LibAccCompose (substA substL)

theorem le_of_add (a b d : Nat) (h : a + d = b) : a <= b := h ▸ Nat.le_add_right a d

def cst : Bool -> AF
  | true => .andG .nil
  | false => .orG .nil

theorem ev_cst (x : Nat -> Bool) : forall b, evA x (cst b) = b
  | true => rfl
  | false => rfl

/-- Variable i: the constant bit i of p below |p|, variable i - |p| above. -/
def sgP : List Bool -> Nat -> AF
  | [], i => .var i
  | b :: _, 0 => cst b
  | _ :: p, i + 1 => sgP p i

theorem ev_sgP (y : List Bool) : forall (p : List Bool) (i : Nat), evA (asg y) (sgP p i) = asg (p ++ y) i
  | [], _ => rfl
  | b :: _, 0 => ev_cst _ b
  | _ :: p, i + 1 => ev_sgP y p i

theorem dp_sgP : forall (p : List Bool) (i : Nat), dpA (sgP p i) <= 1
  | [], _ => Nat.zero_le 1
  | true :: _, 0 => Nat.le_refl 1
  | false :: _, 0 => Nat.le_refl 1
  | _ :: p, i + 1 => dp_sgP p i

theorem mod_sgP (M : Nat) : forall (p : List Bool) (i : Nat), LibAccModelTr.ModLe M (sgP p i)
  | [], i => Found.Pnp2298.modLe_to M (.var i) True.intro
  | true :: _, 0 => Found.Pnp2298.modLe_to M (.andG .nil) True.intro
  | false :: _, 0 => Found.Pnp2298.modLe_to M (.orG .nil) True.intro
  | _ :: p, i + 1 => mod_sgP M p i

theorem oa_sgP : forall (p : List Bool) (i : Nat), (encA (sgP p i) []).length <= i + 4
  | [], i => by
    show (unA i []).length + 1 + 1 <= i + 4
    rw [Found.Pnp2321.len_unA_eq]
    exact Nat.le_of_ble_eq_true (by
      show Nat.ble (0 + i + 1 + 1 + 1) (i + 4) = true
      rw [Nat.zero_add]
      exact Nat.ble_eq_true_of_le (Nat.le_succ _))
  | true :: _, 0 => Nat.le_refl 4
  | false :: _, 0 => Nat.le_refl 4
  | _ :: p, i + 1 => Nat.le_trans (oa_sgP p i) (Nat.le_succ _)

mutual
theorem lenA : forall (f : AF) (r : List Bool), (encA f r).length = (encA f []).length + r.length
  | .var i, r => by
    show (unA i r).length + 1 + 1 = (unA i []).length + 1 + 1 + r.length
    rw [Found.Pnp2321.len_unA_eq, Found.Pnp2321.len_unA_eq]
    show r.length + i + 1 + 1 + 1 = 0 + i + 1 + 1 + 1 + r.length
    lib_nat
  | .neg f, r => by
    show (encA f r).length + 1 + 1 = (encA f []).length + 1 + 1 + r.length
    rw [lenA f r]
    lib_nat
  | .andG l, r => by
    show (encAL l r).length + 1 + 1 + 1 = (encAL l []).length + 1 + 1 + 1 + r.length
    rw [lenL l r]
    lib_nat
  | .orG l, r => by
    show (encAL l r).length + 1 + 1 + 1 = (encAL l []).length + 1 + 1 + 1 + r.length
    rw [lenL l r]
    lib_nat
  | .modG m l, r => by
    show (unA m (encAL l r)).length + 1 + 1 = (unA m (encAL l [])).length + 1 + 1 + r.length
    rw [Found.Pnp2321.len_unA_eq, Found.Pnp2321.len_unA_eq, lenL l r]
    lib_nat
theorem lenL : forall (l : AFL) (r : List Bool), (encAL l r).length = (encAL l []).length + r.length
  | .nil, r => by
    show r.length + 1 = 0 + 1 + r.length
    lib_nat
  | .cons f l, r => by
    show (encA f (encAL l r)).length + 1 = (encA f (encAL l [])).length + 1 + r.length
    rw [lenA f (encAL l r), lenA f (encAL l []), lenL l r]
    lib_nat
end

mutual
theorem len_sub (σ : Nat -> AF) (hσ : forall i, (encA (σ i) []).length <= i + 4) : forall f : AF, (encA (substA σ f) []).length + 1 <= (encA f []).length + (encA f []).length
  | .var i => by
    show (encA (σ i) []).length + 1 <= (unA i []).length + 1 + 1 + ((unA i []).length + 1 + 1)
    rw [Found.Pnp2321.len_unA_eq]
    show (encA (σ i) []).length + 1 <= 0 + i + 1 + 1 + 1 + (0 + i + 1 + 1 + 1)
    refine Nat.le_trans (Nat.add_le_add_right (hσ i) 1) (Nat.le_of_ble_eq_true ?_)
    exact Nat.ble_eq_true_of_le (le_of_add _ _ (i + 1) (by lib_nat))
  | .neg f => by
    have ih := len_sub σ hσ f
    show (encA (substA σ f) []).length + 1 + 1 + 1 <= (encA f []).length + 1 + 1 + ((encA f []).length + 1 + 1)
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ih 1) 1) (le_of_add _ _ 2 (by lib_nat))
  | .andG l => by
    have ih := lenL_sub σ hσ l
    show (encAL (substL σ l) []).length + 1 + 1 + 1 + 1 <=
      (encAL l []).length + 1 + 1 + 1 + ((encAL l []).length + 1 + 1 + 1)
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right ih 1) 1) 1)
      (le_of_add _ _ 3 (by lib_nat))
  | .orG l => by
    have ih := lenL_sub σ hσ l
    show (encAL (substL σ l) []).length + 1 + 1 + 1 + 1 <=
      (encAL l []).length + 1 + 1 + 1 + ((encAL l []).length + 1 + 1 + 1)
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right ih 1) 1) 1)
      (le_of_add _ _ 3 (by lib_nat))
  | .modG m l => by
    have ih := lenL_sub σ hσ l
    show (unA m (encAL (substL σ l) [])).length + 1 + 1 + 1 <= (unA m (encAL l [])).length + 1 + 1 +
      ((unA m (encAL l [])).length + 1 + 1)
    rw [Found.Pnp2321.len_unA_eq, Found.Pnp2321.len_unA_eq]
    have e1 : (encAL (substL σ l) []).length + m + 1 + 1 + 1 + 1 = (encAL (substL σ l) []).length + 1 + (m + 3) := by
      lib_nat
    rw [e1]
    exact Nat.le_trans (Nat.add_le_add_right ih (m + 3)) (le_of_add _ _ (m + 3) (by lib_nat))
theorem lenL_sub (σ : Nat -> AF) (hσ : forall i, (encA (σ i) []).length <= i + 4) : forall l : AFL, (encAL (substL σ l) []).length + 1 <= (encAL l []).length + (encAL l []).length
  | .nil => Nat.le_refl 2
  | .cons f l => by
    have h1 := len_sub σ hσ f
    have h2 := lenL_sub σ hσ l
    show (encA (substA σ f) (encAL (substL σ l) [])).length + 1 + 1 <=
      (encA f (encAL l [])).length + 1 + ((encA f (encAL l [])).length + 1)
    rw [lenA (substA σ f), lenA f]
    have e1 : (encA (substA σ f) []).length + (encAL (substL σ l) []).length + 1 + 1 =
      ((encA (substA σ f) []).length + 1) + ((encAL (substL σ l) []).length + 1) := by lib_nat
    rw [e1]
    exact Nat.le_trans (Nat.add_le_add h1 h2) (le_of_add _ _ 2 (by lib_nat))
end

/-- InAccD is closed under fixing a prefix of polynomial length. -/
theorem acc_prefix (L : List Bool -> Bool) (pre : Nat -> List Bool) (q : PE) (hq : forall n, (pre n).length <= pe q n)
    (h : InAccD L) : InAccD (fun x => L (pre x.length ++ x)) := by
  have ⟨e, d, M, hf⟩ := h
  refine ⟨.add (comp e (.add q .x)) (comp e (.add q .x)), d + 1, M, fun n => ?_⟩
  have ⟨f, hl, hd, hm, hv⟩ := hf ((pre n).length + n)
  refine ⟨substA (sgP (pre n)) f, ?_, ?_, ?_, ?_⟩
  · have hs := len_sub (sgP (pre n)) (fun i => oa_sgP (pre n) i) f
    have hp : pe e ((pre n).length + n) <= pe (comp e (.add q .x)) n := by
      rw [pe_comp]
      exact pe_mono _ _ (Nat.add_le_add_right (hq n) n) e
    have hb := Nat.le_trans hl hp
    exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) hs) (Nat.add_le_add hb hb)
  · exact Nat.le_trans (LibAccCompose.dp_sub _ 1 (dp_sgP (pre n)) f) (Nat.add_le_add_right hd 1)
  · exact Found.Pnp2298.modLe_of M _ (LibAccCompose.mod_sub _ M (mod_sgP M (pre n)) f (Found.Pnp2298.modLe_to M f hm))
  · intro x hx
    rw [LibAccCompose.ev_sub]
    have hc : evA (fun i => evA (asg x) (sgP (pre n) i)) f = evA (asg (pre n ++ x)) f :=
      LibAccCompose.ev_congr _ _ (fun i => ev_sgP x (pre n) i) f
    rw [hc, hv (pre n ++ x) (by rw [Found.Pnp2398.len_appG, hx])]
    show _ = L (pre x.length ++ x)
    rw [hx]

/-- InAccD is closed under complement. -/
theorem acc_neg (L : List Bool -> Bool) (h : InAccD L) : InAccD (fun x => !L x) := by
  have ⟨e, d, M, hf⟩ := h
  refine ⟨.add e (.c 2), d, M, fun n => ?_⟩
  have ⟨f, hl, hd, hm, hv⟩ := hf n
  refine ⟨.neg f, Nat.add_le_add_right hl 2, hd, hm, fun x hx => ?_⟩
  show (!evA (asg x) f) = _
  rw [hv x hx]

end Found.Pnp2448

#print axioms Found.Pnp2448.le_of_add
#print axioms Found.Pnp2448.ev_cst
#print axioms Found.Pnp2448.ev_sgP
#print axioms Found.Pnp2448.dp_sgP
#print axioms Found.Pnp2448.mod_sgP
#print axioms Found.Pnp2448.oa_sgP
#print axioms Found.Pnp2448.lenA
#print axioms Found.Pnp2448.lenL
#print axioms Found.Pnp2448.len_sub
#print axioms Found.Pnp2448.lenL_sub
#print axioms Found.Pnp2448.acc_prefix
#print axioms Found.Pnp2448.acc_neg
