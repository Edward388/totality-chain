/-
  T330 piece 3636. found/Pnp3636 -- H67 route (i), UConv step u2a: a binary counter of polylogarithmic length.
  incB adds one to a little-endian bit list; cnt n is n increments from the empty list, with value n (val_cnt) and
  top bit set (nrm_cnt). A normalized counter v has 2^(|v|-1) <= value (pow_le_val), and the division log is
  monotone from below (lgF_ge, lg_ge: 2^a <= m gives a <= lg m, by structural recursion on the fuel of Nat.div,
  without the core division lemmas). Together: |cnt n| <= lg n + 1 for n >= 1 (len_cnt). This is the state of the
  length scan of the UConv wrapper, so each scan step touches only polylogarithmically many bits.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi
import found.Pnp3635

namespace Found.Pnp3636
set_option autoImplicit false
open Found.Pnp3635 (dd dd_eq pb)

def incB : List Bool -> List Bool
  | [] => [true]
  | false :: r => true :: r
  | true :: r => false :: incB r

def valB : List Bool -> Nat
  | [] => 0
  | b :: r => pb b + 2 * valB r

def cnt : Nat -> List Bool
  | 0 => []
  | n + 1 => incB (cnt n)

theorem val_inc : forall v : List Bool, valB (incB v) = valB v + 1
  | [] => rfl
  | false :: r => by
    show 1 + 2 * valB r = 0 + 2 * valB r + 1
    lib_nat
  | true :: r => by
    show 0 + 2 * valB (incB r) = 1 + 2 * valB r + 1
    rw [val_inc r]
    lib_nat

theorem val_cnt : forall n : Nat, valB (cnt n) = n
  | 0 => rfl
  | n + 1 => by
    show valB (incB (cnt n)) = n + 1
    rw [val_inc, val_cnt n]

/-- the last bit is set (or the list is empty). -/
def nrm : List Bool -> Bool
  | [] => true
  | b :: [] => b
  | _ :: c :: r => nrm (c :: r)

theorem inc_ne : forall v : List Bool, Not (incB v = [])
  | [] => fun e => nomatch e
  | false :: _ => fun e => nomatch e
  | true :: _ => fun e => nomatch e

theorem nrm_cons (b : Bool) (v : List Bool) (hv : Not (v = [])) : nrm (b :: v) = nrm v :=
  match v, hv with
  | [], hv => absurd rfl hv
  | _ :: _, _ => rfl

theorem nrm_inc : forall v : List Bool, nrm v = true -> nrm (incB v) = true
  | [], _ => rfl
  | false :: [], h => Bool.noConfusion h
  | false :: c :: r, h => h
  | true :: r, _ => by
    cases r with
    | nil => rfl
    | cons c r' =>
      have h' : nrm (c :: r') = true := ‹nrm (true :: c :: r') = true›
      show nrm (false :: incB (c :: r')) = true
      rw [nrm_cons false _ (inc_ne _)]
      exact nrm_inc (c :: r') h'

theorem nrm_cnt : forall n : Nat, nrm (cnt n) = true
  | 0 => rfl
  | n + 1 => nrm_inc (cnt n) (nrm_cnt n)

/-- a normalized nonempty counter has value at least 2^(length - 1). -/
theorem pow_le_val : forall (b : Bool) (r : List Bool), nrm (b :: r) = true -> 2 ^ r.length <= valB (b :: r)
  | b, [], h => by
    have hb : b = true := h
    rw [hb]
    exact Nat.le_refl 1
  | b, c :: r, h => by
    have ih := pow_le_val c r h
    show 2 ^ (r.length + 1) <= pb b + 2 * valB (c :: r)
    have e : 2 ^ (r.length + 1) = 2 * 2 ^ r.length := Nat.mul_comm _ _
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (Nat.le_add_left _ _)

theorem go_dd1 (hy : 0 < 2) : forall (q f : Nat) (h : dd q + 1 < f + 1), Nat.div.go 2 hy (f + 1) (dd q + 1) h = q
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (fun h1 => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h1))
  | n + 1, f + 1, h =>
    have h' : dd n + 1 < f + 1 := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt h)
    show Nat.div.go 2 hy (f + 1) (dd n + 1) h' + 1 = n + 1 from congrArg Nat.succ (go_dd1 hy n f h')

theorem half1 (q : Nat) : (q * 2 + 1) / 2 = q := by
  rw [← dd_eq q]
  show Nat.div (dd q + 1) 2 = q
  rw [Nat.div.eq_def]
  exact go_dd1 (Nat.zero_lt_succ 1) q (dd q + 1) (Nat.lt_succ_self _)

/-- every number is a double or a double plus one. -/
theorem par : forall m : Nat, Exists fun q => Exists fun b : Bool => m = q * 2 + pb b
  | 0 => ⟨0, false, rfl⟩
  | m + 1 =>
    match par m with
    | ⟨q, false, hq⟩ => ⟨q, true, by rw [hq]; rfl⟩
    | ⟨q, true, hq⟩ => ⟨q + 1, false, by rw [hq]; show q * 2 + 1 + 1 = (q + 1) * 2 + 0; lib_nat⟩

theorem half_pb (q : Nat) : forall b : Bool, (q * 2 + pb b) / 2 = q
  | false => Found.Pnp3635.half2 q
  | true => half1 q

/-- **the division log is at least a whenever 2^a <= m (fuel at least a + 1).** -/
theorem lgF_ge : forall (a f m : Nat), a <= f -> 2 ^ a <= m -> a <= Found.Pnp2507.lgF (f + 1) m
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | a + 1, f + 1, m, ha, hm =>
    match par m with
    | ⟨q, b, hq⟩ => by
      have hp := Found.Pnp3463.pow_pos1 a
      have h2 : 2 <= m := Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 2).symm)
        (Nat.le_trans (Nat.mul_le_mul_left 2 hp) (Nat.le_of_eq (Nat.mul_comm 2 (2 ^ a))))) hm
      match Nat.le.dest h2 with
      | ⟨k, hk⟩ =>
        have hb : Nat.ble m 1 = false := by rw [← hk, Nat.add_comm 2 k]; rfl
        have hq2 : 2 ^ a <= q := by
          cases Nat.lt_or_ge q (2 ^ a) with
          | inr hge => exact hge
          | inl hlt =>
            have c1 : q * 2 + 2 <= 2 ^ a * 2 := by
              have := Nat.mul_le_mul_right 2 hlt
              rw [show (q + 1) * 2 = q * 2 + 2 by lib_nat] at this
              exact this
            have c2 : m < 2 ^ (a + 1) := by
              rw [hq]
              show q * 2 + pb b < 2 ^ a * 2
              cases b with
              | false => exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ _)) c1
              | true => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) c1
            exact absurd (Nat.lt_of_lt_of_le c2 hm) (Nat.lt_irrefl _)
        have hd : m / 2 = q := by rw [hq]; exact half_pb q b
        show a + 1 <= cond (Nat.ble m 1) 0 (Found.Pnp2507.lgF (f + 1) (m / 2) + 1)
        rw [hb, hd]
        exact Nat.succ_le_succ (lgF_ge a f q (Nat.le_of_succ_le_succ ha) hq2)

theorem lg_ge (a m : Nat) (hm : 2 ^ a <= m) : a <= Found.Pnp2507.lg m :=
  match Nat.le.dest (Nat.le_trans (Found.Pnp2549.lt_pow2 a) hm) with
  | ⟨f, hf⟩ => by
    show a <= Found.Pnp2507.lgF m m
    have e := lgF_ge a (a + f) m (Nat.le_add_right a f) hm
    rw [show a + f + 1 = a + 1 + f by lib_nat, hf] at e
    exact e

/-- **the counter after n increments has at most lg n + 1 bits.** -/
theorem len_cnt (n : Nat) : (cnt n).length <= Found.Pnp2507.lg n + 1 := by
  cases hc : cnt n with
  | nil => exact Nat.zero_le _
  | cons b r =>
    have h1 := pow_le_val b r (by rw [← hc]; exact nrm_cnt n)
    rw [← hc, val_cnt n] at h1
    exact Nat.succ_le_succ (lg_ge r.length n h1)

end Found.Pnp3636

#print axioms Found.Pnp3636.val_inc
#print axioms Found.Pnp3636.val_cnt
#print axioms Found.Pnp3636.inc_ne
#print axioms Found.Pnp3636.nrm_cons
#print axioms Found.Pnp3636.nrm_inc
#print axioms Found.Pnp3636.nrm_cnt
#print axioms Found.Pnp3636.pow_le_val
#print axioms Found.Pnp3636.go_dd1
#print axioms Found.Pnp3636.half1
#print axioms Found.Pnp3636.par
#print axioms Found.Pnp3636.half_pb
#print axioms Found.Pnp3636.lgF_ge
#print axioms Found.Pnp3636.lg_ge
#print axioms Found.Pnp3636.len_cnt
