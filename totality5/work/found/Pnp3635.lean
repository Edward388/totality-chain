/-
  T330 piece 3635. found/Pnp3635 -- H67 route (i), UConv step u1: the table-length test as a halving recursion.
  halfL x keeps one bit of each pair and records the parity of the length; pwF f x halves until one bit is left and
  fails on an odd remainder. plB x decides PowLen x (|x| = 2^lg|x| and 2 <= |x|), the only inputs on which the gap
  problem has yes or no instances (plB_iff). This is the test that the wrapper of UConv runs first.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi
import found.Pnp3463
import found.Pnp3623
import lib.acc.AccMultilin

namespace Found.Pnp3635
set_option autoImplicit false

/-- one bit of each pair, and the parity of the length. -/
def halfL : List Bool -> Prod (List Bool) Bool
  | [] => ([], false)
  | [_] => ([], true)
  | a :: _ :: r => (a :: (halfL r).1, (halfL r).2)

def pb : Bool -> Nat
  | false => 0
  | true => 1

theorem half_len : forall x : List Bool, 2 * (halfL x).1.length + pb (halfL x).2 = x.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: r => by
    show 2 * ((halfL r).1.length + 1) + pb (halfL r).2 = r.length + 1 + 1
    rw [← half_len r]
    generalize (halfL r).1.length = h
    generalize pb (halfL r).2 = p
    lib_nat

/-- the halving test with fuel. -/
def pwF : Nat -> List Bool -> Bool
  | 0, _ => false
  | _ + 1, [] => false
  | _ + 1, [_] => true
  | f + 1, a :: b :: r => (!(halfL (a :: b :: r)).2) && pwF f (halfL (a :: b :: r)).1

/-- the table-length test. -/
def plB (x : List Bool) : Bool := Nat.ble 2 x.length && pwF x.length x

theorem odd_ne_even : forall h m : Nat, Not (2 * h + 1 = 2 * m)
  | _, 0 => fun e => Nat.noConfusion e
  | 0, m + 1 => fun e => by
      have e2 : 0 = 2 * m + 1 := Nat.succ.inj (e.trans (by lib_nat))
      exact Nat.noConfusion e2
  | h + 1, m + 1 => fun e =>
      odd_ne_even h m (Nat.succ.inj (Nat.succ.inj ((by lib_nat : 2 * h + 1 + 1 + 1 = 2 * (h + 1) + 1).trans
        (e.trans (by lib_nat : 2 * (m + 1) = 2 * m + 1 + 1)))))

theorem dbl_inj : forall a b : Nat, 2 * a = 2 * b -> a = b
  | 0, 0, _ => rfl
  | 0, b + 1, e => Nat.noConfusion (e.trans (by lib_nat : 2 * (b + 1) = 2 * b + 1 + 1))
  | a + 1, 0, e => Nat.noConfusion ((by lib_nat : 2 * a + 1 + 1 = 2 * (a + 1)).trans e)
  | a + 1, b + 1, e => congrArg Nat.succ (dbl_inj a b (Nat.succ.inj (Nat.succ.inj
      ((by lib_nat : 2 * a + 1 + 1 = 2 * (a + 1)).trans (e.trans (by lib_nat : 2 * (b + 1) = 2 * b + 1 + 1))))))

theorem half_lt (a b : Bool) (r : List Bool) :
    (halfL (a :: b :: r)).1.length < (a :: b :: r).length := by
  have e := half_len (a :: b :: r)
  rw [← e]
  show (halfL r).1.length + 1 < 2 * ((halfL r).1.length + 1) + pb (halfL r).2
  generalize (halfL r).1.length = m
  generalize pb (halfL r).2 = p
  have s : 2 * (m + 1) + p = m + 1 + 1 + (m + p) := by lib_nat
  rw [s]
  exact Nat.le_add_right _ _

theorem pw_sound : forall (f : Nat) (x : List Bool), pwF f x = true -> Exists fun j => x.length = 2 ^ j
  | 0, _, h => Bool.noConfusion h
  | _ + 1, [], h => Bool.noConfusion h
  | _ + 1, [_], _ => ⟨0, rfl⟩
  | f + 1, a :: b :: r, h => by
    have e := half_len (a :: b :: r)
    cases hp : (halfL (a :: b :: r)).2 with
    | true => rw [show pwF (f + 1) (a :: b :: r) = ((!(halfL (a :: b :: r)).2) && pwF f (halfL (a :: b :: r)).1) from rfl, hp] at h
              exact Bool.noConfusion h
    | false =>
      rw [show pwF (f + 1) (a :: b :: r) = ((!(halfL (a :: b :: r)).2) && pwF f (halfL (a :: b :: r)).1) from rfl, hp] at h
      match pw_sound f _ h with
      | ⟨j, hj⟩ => exact ⟨j + 1, by
          rw [← e, hp, hj]
          show 2 * 2 ^ j + 0 = 2 ^ j * 2
          rw [Nat.add_zero, Nat.mul_comm]⟩

theorem pow_ne_zero2 (j : Nat) : Not ((0 : Nat) = 2 ^ j) := fun e =>
  Nat.not_succ_le_zero 0 (Nat.le_trans (Found.Pnp3463.pow_pos1 j) (Nat.le_of_eq e.symm))

theorem pw_complete : forall (f : Nat) (x : List Bool), x.length <= f -> (Exists fun j => x.length = 2 ^ j) ->
    pwF f x = true
  | 0, [], _, ⟨j, hj⟩ => absurd hj (pow_ne_zero2 j)
  | 0, _ :: _, hl, _ => absurd hl (Nat.not_succ_le_zero _)
  | _ + 1, [], _, ⟨j, hj⟩ => absurd hj (pow_ne_zero2 j)
  | _ + 1, [_], _, _ => rfl
  | f + 1, a :: b :: r, hl, ⟨j, hj⟩ => by
    have e := half_len (a :: b :: r)
    have hlt := half_lt a b r
    match j, hj with
    | 0, hj0 => exact Nat.noConfusion (Nat.succ.inj hj0)
    | k + 1, hjk =>
      have h2 : 2 * (halfL (a :: b :: r)).1.length + pb (halfL (a :: b :: r)).2 = 2 * 2 ^ k :=
        e.trans (hjk.trans (Nat.mul_comm (2 ^ k) 2))
      cases hp : (halfL (a :: b :: r)).2 with
      | true =>
        rw [hp] at h2
        exact absurd h2 (odd_ne_even _ _)
      | false =>
        rw [hp] at h2
        have hh : (halfL (a :: b :: r)).1.length = 2 ^ k := dbl_inj _ _ h2
        show ((!(halfL (a :: b :: r)).2) && pwF f (halfL (a :: b :: r)).1) = true
        rw [hp]
        exact pw_complete f _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hl)) ⟨k, hh⟩

/-- doubling by structural recursion. -/
def dd : Nat -> Nat
  | 0 => 0
  | n + 1 => dd n + 2

theorem dd_eq : forall q : Nat, dd q = q * 2
  | 0 => rfl
  | n + 1 => by
    show dd n + 2 = (n + 1) * 2
    rw [dd_eq n]
    lib_nat

theorem go_dd (hy : 0 < 2) : forall (q f : Nat) (h : dd q < f + 1), Nat.div.go 2 hy (f + 1) (dd q) h = q
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (fun h1 => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h1))
  | n + 1, f + 1, h =>
    have h' : dd n < f + 1 := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt h)
    show Nat.div.go 2 hy (f + 1) (dd n) h' + 1 = n + 1 from congrArg Nat.succ (go_dd hy n f h')

/-- halving a double, without the division lemmas of the core library. -/
theorem half2 (q : Nat) : q * 2 / 2 = q := by
  rw [← dd_eq q]
  show Nat.div (dd q) 2 = q
  rw [Nat.div.eq_def]
  exact go_dd (Nat.zero_lt_succ 1) q (dd q) (Nat.lt_succ_self _)

/-- the division log of a power of two. -/
theorem lgF_pw : forall j f : Nat, j <= f -> Found.Pnp2507.lgF (f + 1) (2 ^ j) = j
  | 0, _, _ => rfl
  | j + 1, 0, h => absurd h (Nat.not_succ_le_zero j)
  | j + 1, f + 1, h => by
    match Nat.le.dest (Found.Pnp3463.pow_pos1 j) with
    | ⟨q, hq⟩ =>
      have hb : Nat.ble (2 ^ (j + 1)) 1 = false := by
        show Nat.ble (2 ^ j * 2) 1 = false
        rw [← hq]
        rw [show (1 + q) * 2 = q * 2 + 1 + 1 by lib_nat]
        rfl
      have hd : 2 ^ (j + 1) / 2 = 2 ^ j := half2 (2 ^ j)
      show cond (Nat.ble (2 ^ (j + 1)) 1) 0 (Found.Pnp2507.lgF (f + 1) (2 ^ (j + 1) / 2) + 1) = j + 1
      rw [hb, hd]
      show Found.Pnp2507.lgF (f + 1) (2 ^ j) + 1 = j + 1
      rw [lgF_pw j f (Nat.le_of_succ_le_succ h)]

theorem lg_pw (j : Nat) : Found.Pnp2507.lg (2 ^ j) = j :=
  match Nat.le.dest (Found.Pnp2549.lt_pow2 j) with
  | ⟨f, hf⟩ => by
    have e : Found.Pnp2507.lgF (j + f + 1) (2 ^ j) = j := lgF_pw j (j + f) (Nat.le_add_right j f)
    rw [show j + f + 1 = j + 1 + f by lib_nat, hf] at e
    exact e

/-- **plB decides PowLen.** -/
theorem plB_sound (x : List Bool) (h : plB x = true) : Found.Pnp3623.PowLen x :=
  match pw_sound x.length x (LibAccMultilin.and_r _ _ h) with
  | ⟨j, hj⟩ => ⟨by rw [hj, lg_pw j], Nat.le_of_ble_eq_true (LibAccMultilin.and_l _ _ h)⟩

theorem plB_complete (x : List Bool) (h : Found.Pnp3623.PowLen x) : plB x = true := by
  show (Nat.ble 2 x.length && pwF x.length x) = true
  rw [Nat.ble_eq_true_of_le h.2, pw_complete x.length x (Nat.le_refl _) ⟨_, h.1⟩]
  rfl

/-- off tables the gap yes set is empty: every yes instance has PowLen. -/
theorem yes_pl (k : Nat) (x : List Bool) (hy : Found.Pnp2514.yesG (k + 1) x) : Found.Pnp3623.PowLen x := by
  refine ⟨hy.1, ?_⟩
  match hy.2 with
  | ⟨C, o, hC, _, ho, _⟩ =>
    cases hL : Found.Pnp2507.lg x.length with
    | zero =>
      rw [hL] at ho hC
      have hc0 : C.length = 0 := Nat.le_antisymm (Nat.le_trans hC (Nat.le_of_eq (Nat.zero_pow (Nat.zero_lt_succ k)))) (Nat.zero_le _)
      rw [hc0] at ho
      exact absurd ho (Nat.not_lt_zero o)
    | succ l =>
      rw [hy.1, hL]
      show 2 <= 2 ^ l * 2
      exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul 2).symm) (Nat.mul_le_mul_right 2 (Found.Pnp3463.pow_pos1 l))

end Found.Pnp3635

#print axioms Found.Pnp3635.half_len
#print axioms Found.Pnp3635.odd_ne_even
#print axioms Found.Pnp3635.dbl_inj
#print axioms Found.Pnp3635.half_lt
#print axioms Found.Pnp3635.pw_sound
#print axioms Found.Pnp3635.pow_ne_zero2
#print axioms Found.Pnp3635.pw_complete
#print axioms Found.Pnp3635.dd_eq
#print axioms Found.Pnp3635.go_dd
#print axioms Found.Pnp3635.half2
#print axioms Found.Pnp3635.lgF_pw
#print axioms Found.Pnp3635.lg_pw
#print axioms Found.Pnp3635.plB_sound
#print axioms Found.Pnp3635.plB_complete
#print axioms Found.Pnp3635.yes_pl
