/-
  T330 piece 2446. found/Pnp2446 -- size bounds for the formula evaluator (M8, evaluator step 3).

  The weight W of a stack counts 1 for a NOT / AND / OR frame and m + c + 1 for a MOD frame with modulus m and
  counter c; ms st = |code| + W stk. One machine step raises ms by at most |x| + 1 (ms_step): a gate tag pushes a
  frame no heavier than the code it consumes, a MOD counter grows by at most one, and an error state takes the
  input x as its code. The encoded state is at most 52 ms + 2|x| + 80 long (encS_len, via stk_len).
    * W, ms, le_of_add, inc_le, ms_step, frE_len, stk_len, encS_len.
  CIC dependence: none.
-/
import found.Pnp2445

namespace Found.Pnp2446

set_option autoImplicit false

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Pnp760 (decU)
open Found.Pnp2316 (St Md Fr LK stepE stepF stepL stepD varSt mdSt inc feedK closeK)
open Found.Pnp2444

def W : List Fr -> Nat
  | [] => 0
  | .ng :: s => W s + 1
  | .lst (.an _) :: s => W s + 1
  | .lst (.orr _) :: s => W s + 1
  | .lst (.md m c) :: s => W s + m + c + 1

def ms (st : St) : Nat := st.code.length + W st.stk

theorem le_of_add (a b d : Nat) (h : a + d = b) : a <= b := h ▸ Nat.le_add_right a d

theorem inc_le (m c : Nat) : inc m c <= c + 1 := by
  show (match Nat.beq (c + 1) m with | true => 0 | false => c + 1) <= c + 1
  cases Nat.beq (c + 1) m with
  | true => exact Nat.zero_le _
  | false => exact Nat.le_refl _

theorem dp_add (n : Nat) : forall r : List Bool, n <= r.length -> (dp n r).length + n = r.length
  | [], h => by
    cases n with
    | zero => rfl
    | succ n => exact absurd h (Nat.not_succ_le_zero _)
  | b :: r, h => by
    cases n with
    | zero => rfl
    | succ n =>
      show (dp n r).length + (n + 1) = r.length + 1
      rw [<- Nat.add_assoc, dp_add n r (Nat.le_of_succ_le_succ h)]

theorem ms_F (x : List Bool) (code : List Bool) (stk : List Fr) :
    ms (stepF x stk code) <= code.length + W stk + x.length + 1 := by
  match code with
  | [] => exact le_of_add _ _ 1 (by show x.length + W stk + 1 = 0 + W stk + x.length + 1; lib_nat)
  | [b] => exact le_of_add _ _ 2 (by show x.length + W stk + 2 = 0 + 1 + W stk + x.length + 1; lib_nat)
  | false :: false :: r =>
    show ms (varSt x stk r (decU r)) <= _
    have hd := decU_lead r
    cases Nat.lt_or_ge (lead r) r.length with
    | inl hl =>
      rw [hd.1 hl]
      show (dp (lead r + 1) r).length + W stk <= _
      have a := Found.Pnp246.dp_len (lead r + 1) r
      refine Nat.le_trans (Nat.add_le_add_right a _) (le_of_add _ _ (x.length + 3) ?_)
      show r.length + W stk + (x.length + 3) = r.length + 1 + 1 + W stk + x.length + 1
      lib_nat
    | inr hg =>
      rw [hd.2 hg]
      exact le_of_add _ _ (x.length + 3) (by show r.length + W stk + (x.length + 3) = r.length + 1 + 1 + W stk + x.length + 1; lib_nat)
  | false :: true :: r =>
    exact le_of_add _ _ (x.length + 2) (by show r.length + (W stk + 1) + (x.length + 2) = r.length + 1 + 1 + W stk + x.length + 1; lib_nat)
  | [true, false] =>
    exact le_of_add _ _ 3 (by show x.length + W stk + 3 = 0 + 1 + 1 + W stk + x.length + 1; lib_nat)
  | true :: false :: false :: r =>
    exact le_of_add _ _ (x.length + 3) (by show r.length + (W stk + 1) + (x.length + 3) = r.length + 1 + 1 + 1 + W stk + x.length + 1; lib_nat)
  | true :: false :: true :: r =>
    exact le_of_add _ _ (x.length + 3) (by show r.length + (W stk + 1) + (x.length + 3) = r.length + 1 + 1 + 1 + W stk + x.length + 1; lib_nat)
  | true :: true :: r =>
    show ms (mdSt stk r (decU r)) <= _
    have hd := decU_lead r
    cases Nat.lt_or_ge (lead r) r.length with
    | inl hl =>
      rw [hd.1 hl]
      show (dp (lead r + 1) r).length + (W stk + lead r + 0 + 1) <= _
      have a := dp_add (lead r + 1) r hl
      refine le_of_add _ _ (x.length + 3) ?_
      show (dp (lead r + 1) r).length + (W stk + lead r + 0 + 1) + (x.length + 3) = r.length + 1 + 1 + W stk + x.length + 1
      rw [<- a]
      generalize (dp (lead r + 1) r).length = D
      generalize lead r = m
      lib_nat
    | inr hg =>
      rw [hd.2 hg]
      exact le_of_add _ _ (x.length + 3) (by show r.length + W stk + (x.length + 3) = r.length + 1 + 1 + W stk + x.length + 1; lib_nat)

theorem ms_L (x : List Bool) (code : List Bool) (stk : List Fr) :
    ms (stepL code stk) <= code.length + W stk + x.length + 1 := by
  match code, stk with
  | [], s => exact le_of_add _ _ (x.length + 1) (by show 0 + W s + (x.length + 1) = 0 + W s + x.length + 1; lib_nat)
  | true :: r, s => exact le_of_add _ _ (x.length + 2) (by show r.length + W s + (x.length + 2) = r.length + 1 + W s + x.length + 1; lib_nat)
  | false :: r, [] => exact le_of_add _ _ (x.length + 2) (by show r.length + 0 + (x.length + 2) = r.length + 1 + 0 + x.length + 1; lib_nat)
  | false :: r, .ng :: s => exact le_of_add _ _ (x.length + 3) (by show r.length + W s + (x.length + 3) = r.length + 1 + (W s + 1) + x.length + 1; lib_nat)
  | false :: r, .lst (.an b) :: s => exact le_of_add _ _ (x.length + 3) (by show r.length + W s + (x.length + 3) = r.length + 1 + (W s + 1) + x.length + 1; lib_nat)
  | false :: r, .lst (.orr b) :: s => exact le_of_add _ _ (x.length + 3) (by show r.length + W s + (x.length + 3) = r.length + 1 + (W s + 1) + x.length + 1; lib_nat)
  | false :: r, .lst (.md m c) :: s => exact le_of_add _ _ (m + c + x.length + 3) (by show r.length + W s + (m + c + x.length + 3) = r.length + 1 + (W s + m + c + 1) + x.length + 1; lib_nat)

theorem ms_D (x : List Bool) (v : Bool) (code : List Bool) (stk : List Fr) :
    ms (stepD v code stk) <= code.length + W stk + x.length + 1 := by
  match stk with
  | [] => exact le_of_add _ _ (x.length + 1) (by show code.length + 0 + (x.length + 1) = code.length + 0 + x.length + 1; lib_nat)
  | .ng :: s => exact le_of_add _ _ (x.length + 2) (by show code.length + W s + (x.length + 2) = code.length + (W s + 1) + x.length + 1; lib_nat)
  | .lst (.an b) :: s => exact le_of_add _ _ (x.length + 1) (by show code.length + (W s + 1) + (x.length + 1) = code.length + (W s + 1) + x.length + 1; lib_nat)
  | .lst (.orr b) :: s => exact le_of_add _ _ (x.length + 1) (by show code.length + (W s + 1) + (x.length + 1) = code.length + (W s + 1) + x.length + 1; lib_nat)
  | .lst (.md m c) :: s =>
    cases v with
    | false => exact le_of_add _ _ (x.length + 1) (by show code.length + (W s + m + c + 1) + (x.length + 1) = code.length + (W s + m + c + 1) + x.length + 1; lib_nat)
    | true =>
      show code.length + (W s + m + inc m c + 1) <= code.length + (W s + m + c + 1) + x.length + 1
      refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (inc_le m c) _) 1) _) ?_
      exact le_of_add _ _ x.length (by lib_nat)

theorem ms_step (x : List Bool) (st : St) : ms (stepE x st) <= ms st + x.length + 1 := by
  cases st with
  | mk md code stk =>
    cases md with
    | F => exact ms_F x code stk
    | L => exact ms_L x code stk
    | D v => exact ms_D x v code stk
    | done v => exact le_of_add _ _ (x.length + 1) (by show code.length + W stk + (x.length + 1) = code.length + W stk + x.length + 1; lib_nat)
    | err => exact le_of_add _ _ (x.length + 1) (by show code.length + W stk + (x.length + 1) = code.length + W stk + x.length + 1; lib_nat)

/-! Lengths. -/

theorem enc_l (a b : List Bool) : (enc a b).length = a.length + a.length + 2 + b.length := enc_len a b

theorem stk_len : forall s : List Fr, (stkE s).length <= 26 * W s + 30
  | [] => Nat.le_refl 30
  | .ng :: s => by
    show (enc (frE .ng) (stkE s)).length <= 26 * (W s + 1) + 30
    rw [enc_l]
    have ih := stk_len s
    exact Nat.le_trans (Nat.add_le_add_left ih _) (le_of_add _ _ 12 (by show 6 + 6 + 2 + (26 * W s + 30) + 12 = 26 * (W s + 1) + 30; lib_nat))
  | .lst (.an b) :: s => by
    show (enc (frE (.lst (.an b))) (stkE s)).length <= 26 * (W s + 1) + 30
    rw [enc_l]
    have ih := stk_len s
    have hf : (frE (.lst (.an b))).length <= 12 := by cases b <;> exact Nat.le_of_ble_eq_true rfl
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hf hf) 2) ih) ?_
    exact le_of_add _ _ 0 (by lib_nat)
  | .lst (.orr b) :: s => by
    show (enc (frE (.lst (.orr b))) (stkE s)).length <= 26 * (W s + 1) + 30
    rw [enc_l]
    have ih := stk_len s
    have hf : (frE (.lst (.orr b))).length <= 12 := by cases b <;> exact Nat.le_of_ble_eq_true rfl
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hf hf) 2) ih) ?_
    exact le_of_add _ _ 0 (by lib_nat)
  | .lst (.md m c) :: s => by
    show (enc (frE (.lst (.md m c))) (stkE s)).length <= 26 * (W s + m + c + 1) + 30
    rw [enc_l]
    have ih := stk_len s
    have hf : (frE (.lst (.md m c))).length = m + m + c + c + 12 := by
      show (enc (tr 3) (enc (tr m) (enc (tr c) []))).length = _
      rw [enc_l, enc_l, enc_l, tr_len, tr_len, tr_len]
      show 3 + 3 + 2 + (m + m + 2 + (c + c + 2 + 0)) = m + m + c + c + 12
      lib_nat
    rw [hf]
    refine Nat.le_trans (Nat.add_le_add_left ih _) (le_of_add _ _ (22 * m + 22 * c) ?_)
    lib_nat

theorem mdK_le : forall md : Md, mdK md <= 4
  | .F => Nat.zero_le 4
  | .L => Nat.le_add_left 1 3
  | .D _ => Nat.le_add_left 2 2
  | .done _ => Nat.le_add_left 3 1
  | .err => Nat.le_refl 4

theorem b2u_le : forall b : Bool, (b2u b).length <= 1
  | true => Nat.le_refl 1
  | false => Nat.zero_le 1

theorem mdV_le : forall md : Md, (mdV md).length <= 1
  | .F => Nat.zero_le 1
  | .L => Nat.zero_le 1
  | .D v => b2u_le v
  | .done v => b2u_le v
  | .err => Nat.zero_le 1

theorem ar9 (k v c s x w : Nat) (hk : k <= 4) (hv : v <= 1) (hs : s <= 26 * w + 30) :
    k + k + 2 + (v + v + 2 + (c + c + 2 + (s + s + 2 + (x + x + 2 + 0)))) <= 52 * (c + w) + 2 * x + 80 := by
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hk hk) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hv hv) 2)
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hs hs) 2) _) _))) ?_
  exact le_of_add _ _ (50 * c) (by lib_nat)

theorem encS_len (x : List Bool) (st : St) : (encS x st).length <= 52 * ms st + 2 * x.length + 80 := by
  show (enc (tr (mdK st.md)) (enc (mdV st.md) (enc st.code (enc (stkE st.stk) (enc x []))))).length <= _
  rw [enc_l, enc_l, enc_l, enc_l, enc_l, tr_len]
  exact ar9 _ _ _ _ _ _ (mdK_le _) (mdV_le _) (stk_len _)

end Found.Pnp2446

#print axioms Found.Pnp2446.le_of_add
#print axioms Found.Pnp2446.inc_le
#print axioms Found.Pnp2446.dp_add
#print axioms Found.Pnp2446.ms_F
#print axioms Found.Pnp2446.ms_L
#print axioms Found.Pnp2446.ms_D
#print axioms Found.Pnp2446.ms_step
#print axioms Found.Pnp2446.enc_l
#print axioms Found.Pnp2446.stk_len
#print axioms Found.Pnp2446.mdK_le
#print axioms Found.Pnp2446.b2u_le
#print axioms Found.Pnp2446.mdV_le
#print axioms Found.Pnp2446.ar9
#print axioms Found.Pnp2446.encS_len
