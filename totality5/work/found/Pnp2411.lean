/-
  T330 piece 2411. found/Pnp2411 -- the order of the end-case scan covers every word (cell 3, step (S0')).

  val r is the bijective binary value of a reversed word (low bit on top): val [] = 0, val (0 :: t) = 2 val t + 1,
  val (1 :: t) = 2 val t + 2. val_inc: val (incR r) = val r + 1, so itr j [] (incR applied j times to []) has value
  j; val_inj and itr_val: every reversed word r is itr (val r) []. pw_lo, pw_hi: 2^|r| <= val r + 1 and
  val r + 2 <= 2^(|r| + 1). With E + 1 = 2^(B+1): lt_iff, val r < E exactly when |r| <= B; enum_iff, some word w
  with |w| <= B has g w exactly when some j < E has g (rev (itr j [])); exit_len, itr E [] is longer than B. So
  the scan that starts at [] and stops at the first word longer than B visits every word of length at most B.
    * val, val_inc, itr, itr_succ, val_itr, ne0_odd, ne0_even, ev_od, dbl_inj, val_inj, itr_val, len_inc, pw_lo,
      pw_hi, pow2_mono, lt_iff, enum_iff, exit_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2410
import lib.Semi

namespace Found.Pnp2411

set_option autoImplicit false

open Found.Pnp20 (revApp)
open Found.Pnp2410 (incR)

def val : List Bool -> Nat
  | [] => 0
  | false :: t => 2 * val t + 1
  | true :: t => 2 * val t + 2

theorem val_inc : forall r : List Bool, val (incR r) = val r + 1
  | [] => rfl
  | false :: _ => rfl
  | true :: t => by
    show 2 * val (incR t) + 1 = 2 * val t + 2 + 1
    rw [val_inc t]
    lib_nat

def itr : Nat -> List Bool -> List Bool
  | 0, r => r
  | j + 1, r => itr j (incR r)

theorem itr_succ : forall (j : Nat) (r : List Bool), itr (j + 1) r = incR (itr j r)
  | 0, _ => rfl
  | j + 1, r => itr_succ j (incR r)

theorem val_itr : forall (j : Nat) (r : List Bool), val (itr j r) = val r + j
  | 0, _ => rfl
  | j + 1, r => by
    show val (itr j (incR r)) = val r + (j + 1)
    rw [val_itr j (incR r), val_inc]
    lib_nat

theorem ne0_odd (a : Nat) (h : 0 = 2 * a + 1) : False := Nat.noConfusion h

theorem ne0_even (a : Nat) (h : 0 = 2 * a + 2) : False := Nat.noConfusion h

theorem ev_od : forall (a b : Nat), 2 * a = 2 * b + 1 -> False
  | 0, _, h => Nat.noConfusion h
  | a + 1, 0, h => by
    have e : 2 * (a + 1) = 2 * a + 1 + 1 := by lib_nat
    rw [e] at h
    exact Nat.noConfusion (Nat.succ.inj h)
  | a + 1, b + 1, h => by
    have e1 : 2 * (a + 1) = 2 * a + 1 + 1 := by lib_nat
    have e2 : 2 * (b + 1) + 1 = 2 * b + 1 + 1 + 1 := by lib_nat
    rw [e1, e2] at h
    exact ev_od a b (Nat.succ.inj (Nat.succ.inj h))

theorem dbl_inj : forall (a b : Nat), 2 * a = 2 * b -> a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    have e : 2 * (b + 1) = 2 * b + 1 + 1 := by lib_nat
    rw [e] at h
    exact Nat.noConfusion h
  | a + 1, 0, h => by
    have e : 2 * (a + 1) = 2 * a + 1 + 1 := by lib_nat
    rw [e] at h
    exact Nat.noConfusion h
  | a + 1, b + 1, h => by
    have e1 : 2 * (a + 1) = 2 * a + 1 + 1 := by lib_nat
    have e2 : 2 * (b + 1) = 2 * b + 1 + 1 := by lib_nat
    rw [e1, e2] at h
    rw [dbl_inj a b (Nat.succ.inj (Nat.succ.inj h))]

theorem val_inj : forall (r s : List Bool), val r = val s -> r = s
  | [], [], _ => rfl
  | [], false :: t, h => (ne0_odd (val t) h).elim
  | [], true :: t, h => (ne0_even (val t) h).elim
  | false :: t, [], h => (ne0_odd (val t) h.symm).elim
  | true :: t, [], h => (ne0_even (val t) h.symm).elim
  | false :: t, false :: u, h => by
    have h' : 2 * val t = 2 * val u := Nat.succ.inj h
    rw [val_inj t u (dbl_inj _ _ h')]
  | true :: t, true :: u, h => by
    have h' : 2 * val t = 2 * val u := Nat.succ.inj (Nat.succ.inj h)
    rw [val_inj t u (dbl_inj _ _ h')]
  | false :: t, true :: u, h => by
    have h' : 2 * val t = 2 * val u + 1 := Nat.succ.inj h
    exact (ev_od _ _ h').elim
  | true :: t, false :: u, h => by
    have h' : 2 * val u = 2 * val t + 1 := (Nat.succ.inj h).symm
    exact (ev_od _ _ h').elim

theorem itr_val (r : List Bool) : itr (val r) [] = r := by
  apply val_inj
  rw [val_itr]
  exact Nat.zero_add _

theorem len_inc : forall r : List Bool, r.length <= (incR r).length
  | [] => Nat.zero_le 1
  | false :: _ => Nat.le_refl _
  | true :: t => Nat.succ_le_succ (len_inc t)

theorem pw_lo : forall r : List Bool, 2 ^ r.length <= val r + 1
  | [] => Nat.le_refl 1
  | false :: t => by
    show 2 ^ t.length * 2 <= 2 * val t + 1 + 1
    have h := Nat.mul_le_mul_right 2 (pw_lo t)
    have e : (val t + 1) * 2 = 2 * val t + 1 + 1 := by lib_nat
    rw [e] at h
    exact h
  | true :: t => by
    show 2 ^ t.length * 2 <= 2 * val t + 2 + 1
    have h := Nat.mul_le_mul_right 2 (pw_lo t)
    have e : (val t + 1) * 2 = 2 * val t + 2 := by lib_nat
    rw [e] at h
    exact Nat.le_succ_of_le h

theorem pw_hi : forall r : List Bool, val r + 2 <= 2 ^ (r.length + 1)
  | [] => Nat.le_refl 2
  | false :: t => by
    show 2 * val t + 1 + 2 <= 2 ^ (t.length + 1) * 2
    have h := Nat.mul_le_mul_right 2 (pw_hi t)
    have e : (val t + 2) * 2 = 2 * val t + 1 + 2 + 1 := by lib_nat
    rw [e] at h
    exact Nat.le_of_succ_le h
  | true :: t => by
    show 2 * val t + 2 + 2 <= 2 ^ (t.length + 1) * 2
    have h := Nat.mul_le_mul_right 2 (pw_hi t)
    have e : (val t + 2) * 2 = 2 * val t + 2 + 2 := by lib_nat
    rw [e] at h
    exact h

theorem pow2_mono : forall (a b : Nat), a <= b -> 2 ^ a <= 2 ^ b
  | a, 0, h => by
    have e : a = 0 := Nat.le_antisymm h (Nat.zero_le a)
    rw [e]
    exact Nat.le_refl 1
  | 0, b + 1, _ => Nat.le_trans (Nat.le_succ 1) (Found.Pnp2403.pow_ge 1 b)
  | a + 1, b + 1, h => Nat.mul_le_mul_right 2 (pow2_mono a b (Nat.le_of_succ_le_succ h))

theorem lt_iff (B E : Nat) (hE : E + 1 = 2 ^ (B + 1)) (r : List Bool) : (val r < E -> r.length <= B) /\
    (r.length <= B -> val r < E) := by
  refine And.intro (fun h => ?_) (fun h => ?_)
  · cases Nat.lt_or_ge B r.length with
    | inl hl =>
      have a := Nat.le_trans (pow2_mono (B + 1) r.length hl) (pw_lo r)
      rw [← hE] at a
      exact absurd (Nat.le_of_succ_le_succ a) (Nat.not_le_of_gt h)
    | inr hg => exact hg
  · have a := Nat.le_trans (pw_hi r) (pow2_mono (r.length + 1) (B + 1) (Nat.succ_le_succ h))
    rw [← hE] at a
    exact Nat.le_of_succ_le_succ a

theorem enum_iff (B E : Nat) (hE : E + 1 = 2 ^ (B + 1)) (g : List Bool -> Bool) :
    (Exists fun w : List Bool => w.length <= B /\ g w = true) <->
      (Exists fun j => j < E /\ g (revApp (itr j []) []) = true) := by
  constructor
  · intro ⟨w, hw, gw⟩
    refine ⟨val (revApp w []), ?_, ?_⟩
    · apply (lt_iff B E hE (revApp w [])).2
      rw [Found.Pnp2389.len_rev]
      exact hw
    · rw [itr_val, Found.Pnp2352.rev_rev, Found.Pnp2360.app_nil2]
      exact gw
  · intro ⟨j, hj, gj⟩
    refine ⟨revApp (itr j []) [], ?_, gj⟩
    rw [Found.Pnp2389.len_rev]
    have hv : val (itr j []) < E := by
      rw [val_itr]
      show 0 + j < E
      rw [Nat.zero_add]
      exact hj
    exact (lt_iff B E hE (itr j [])).1 hv

theorem exit_len (B E : Nat) (hE : E + 1 = 2 ^ (B + 1)) : Nat.ble (itr E []).length B = false := by
  cases hb : Nat.ble (itr E []).length B with
  | false => rfl
  | true =>
    have a := (lt_iff B E hE (itr E [])).2 (Found.Pnp2367.ble_le _ _ hb)
    rw [val_itr] at a
    show true = false
    exact absurd (Nat.le_of_eq (Nat.zero_add E).symm) (Nat.not_le_of_gt a)

end Found.Pnp2411

#print axioms Found.Pnp2411.val_inc
#print axioms Found.Pnp2411.itr_succ
#print axioms Found.Pnp2411.val_itr
#print axioms Found.Pnp2411.ne0_odd
#print axioms Found.Pnp2411.ne0_even
#print axioms Found.Pnp2411.ev_od
#print axioms Found.Pnp2411.dbl_inj
#print axioms Found.Pnp2411.val_inj
#print axioms Found.Pnp2411.itr_val
#print axioms Found.Pnp2411.len_inc
#print axioms Found.Pnp2411.pw_lo
#print axioms Found.Pnp2411.pw_hi
#print axioms Found.Pnp2411.pow2_mono
#print axioms Found.Pnp2411.lt_iff
#print axioms Found.Pnp2411.enum_iff
#print axioms Found.Pnp2411.exit_len
