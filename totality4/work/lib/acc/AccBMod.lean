/-
  lib/acc/AccBMod.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1 (C0)): the balanced residue.
  For m > 0 and an integer a, bmod m a is the representative of a mod m in [-(m-1)/2, m/2] (floor division), defined from
  the natural-number remainder md without core's Int division lemmas.
    emd m a          the residue of a in [0, m)          emd_spec: a = emd m a + m * eqt m a, emd_unique, emd_add_mul
    bmod m a         balanced residue
    bmod_range       bmod m a = r with 2r ≤ m, or bmod m a = -(n+1) with 2(n+1) < m
    bmod_ofNat, bmod_negSucc   values in that range are fixed (|a| ≤ (m-1)/2 ⇒ bmod m a = a)
    bmod_add_mul     bmod m (a + m t) = bmod m a;  bmod_spec: bmod m a = a + m t for some t;  cong_of_bmod_eq
    bmod_bmod        bmod m (bmod (m c) a) = bmod m a  (so (a bmod m^k) bmod m = a bmod m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntRing
import lib.ModN

namespace LibAccBMod
open LibMod LibInt

theorem ble_true : ∀ k a : Nat, Nat.ble a (k + a) = true
  | 0, 0 => rfl
  | _ + 1, 0 => rfl
  | k, a + 1 => ble_true k a

theorem ble_false : ∀ k a : Nat, Nat.ble (k + 1 + a) a = false
  | _, 0 => rfl
  | k, a + 1 => ble_false k a

theorem ble_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  match Nat.le.dest h with
  | ⟨k, hk⟩ => by rw [← hk, Nat.add_comm]; exact ble_true k a

theorem ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false :=
  match Nat.le.dest h with
  | ⟨k, hk⟩ => by rw [← hk, show b + 1 + k = k + 1 + b by lib_nat]; exact ble_false k b

theorem le_of_ble : ∀ a b : Nat, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (le_of_ble a b h)

theorem lt_of_ble_false : ∀ a b : Nat, Nat.ble a b = false → b < a
  | 0, 0, h => nomatch h
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (lt_of_ble_false a b h)

theorem add_cancel_r {x y : Nat} : ∀ {c : Nat}, x + c = y + c → x = y
  | 0, h => h
  | _ + 1, h => add_cancel_r (Nat.succ.inj h)

theorem sub_cancel (k : Nat) : ∀ r, (k + r) - r = k
  | 0 => rfl
  | r + 1 => (nsub_succ_succ (k + r) r).trans (sub_cancel k r)

theorem sub_eq_of {r k m : Nat} (h : r + 1 + k = m) : m - 1 - r = k := by
  subst h; rw [show r + 1 + k = k + r + 1 by lib_nat]; exact sub_cancel k r

theorem lt_of_two {m : Nat} (hm : 0 < m) : ∀ {r : Nat}, 2 * r ≤ m → r < m
  | 0, _ => hm
  | r + 1, h => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (r + 1))
      (Nat.le.intro (show r + 1 + 1 + r = 2 * (r + 1) by lib_nat))) h

/-- residue of an integer in [0, m). -/
def emd (m : Nat) : Int → Nat
  | Int.ofNat n => md m n
  | Int.negSucc n => m - 1 - md m n

/-- the matching quotient. -/
def eqt (m : Nat) : Int → Int
  | Int.ofNat n => Int.ofNat (dv m n)
  | Int.negSucc n => Int.negSucc (dv m n)

section
variable {m : Nat} (hm : 0 < m)
include hm

theorem emd_lt : ∀ a : Int, emd m a < m
  | Int.ofNat n => md_lt hm n
  | Int.negSucc n => by
    show m - 1 - md m n < m
    have hl := md_lt hm n
    generalize md m n = r at hl ⊢
    match Nat.le.dest hl with
    | ⟨k, hk⟩ =>
      rw [sub_eq_of hk]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le.intro (show k + 1 + r = m by rw [← hk]; lib_nat))

theorem emd_spec : ∀ a : Int, a = Int.ofNat (emd m a) + Int.ofNat m * eqt m a
  | Int.ofNat n => by
    show Int.ofNat n = Int.ofNat (md m n + m * dv m n)
    exact congrArg Int.ofNat ((spec m n).trans (Nat.add_comm _ _))
  | Int.negSucc n => by
    show Int.negSucc n = Int.ofNat (m - 1 - md m n) + Int.ofNat m * Int.negSucc (dv m n)
    have hs := spec m n
    have hl := md_lt hm n
    generalize md m n = r at hs hl ⊢
    generalize dv m n = d at hs
    match Nat.le.dest hl with
    | ⟨k, hk⟩ =>
      rw [sub_eq_of hk]
      subst hk; subst hs
      show -((Int.ofNat r + 1 + Int.ofNat k) * Int.ofNat d + Int.ofNat r + 1) =
        Int.ofNat k + (Int.ofNat r + 1 + Int.ofNat k) * -(Int.ofNat d + 1)
      lib_int

theorem emd_unique {r : Nat} (hr : r < m) : ∀ q : Int, emd m (Int.ofNat r + Int.ofNat m * q) = r
  | Int.ofNat d => by
    show md m (r + m * d) = r
    rw [md_add_mul hm r d]; exact md_of_lt hm hr
  | Int.negSucc d => by
    match Nat.le.dest hr with
    | ⟨k, hk⟩ =>
      subst hk
      have e : Int.ofNat r + Int.ofNat (r + 1 + k) * Int.negSucc d = Int.negSucc ((r + 1 + k) * d + k) := by
        show Int.ofNat r + (Int.ofNat r + 1 + Int.ofNat k) * -(Int.ofNat d + 1) =
          -((Int.ofNat r + 1 + Int.ofNat k) * Int.ofNat d + Int.ofNat k + 1)
        lib_int
      rw [e]
      show (r + 1 + k) - 1 - md (r + 1 + k) ((r + 1 + k) * d + k) = r
      rw [show (r + 1 + k) * d + k = k + (r + 1 + k) * d by lib_nat, md_add_mul hm,
        md_of_lt hm (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le.intro (show k + 1 + r = r + 1 + k by lib_nat)))]
      exact sub_eq_of (show k + 1 + r = r + 1 + k by lib_nat)

theorem emd_add_mul (a t : Int) : emd m (a + Int.ofNat m * t) = emd m a := by
  have e : a + Int.ofNat m * t = Int.ofNat (emd m a) + Int.ofNat m * (eqt m a + t) := by
    have hs := emd_spec hm a
    generalize Int.ofNat (emd m a) = R at hs ⊢
    generalize eqt m a = Q at hs ⊢
    generalize Int.ofNat m = M at hs ⊢
    rw [hs]; lib_int
  rw [e]; exact emd_unique hm (emd_lt hm a) _

end

/-- **Balanced residue** of a modulo m, in [-(m-1)/2, m/2]. -/
def bmod (m : Nat) (a : Int) : Int :=
  match Nat.ble (2 * emd m a) m with
  | true => Int.ofNat (emd m a)
  | false => Int.ofNat (emd m a) - Int.ofNat m

section
variable {m : Nat} (hm : 0 < m)
include hm

theorem bmod_add_mul (a t : Int) : bmod m (a + Int.ofNat m * t) = bmod m a := by
  unfold bmod; rw [emd_add_mul hm a t]

theorem bmod_spec (a : Int) : ∃ t : Int, bmod m a = a + Int.ofNat m * t := by
  have hs := emd_spec hm a
  unfold bmod
  generalize emd m a = r at hs ⊢
  generalize eqt m a = Q at hs
  cases Nat.ble (2 * r) m
  · exact ⟨-Q - 1, by
      show Int.ofNat r - Int.ofNat m = a + Int.ofNat m * (-Q - 1)
      rw [hs]; lib_int⟩
  · exact ⟨-Q, by
      show Int.ofNat r = a + Int.ofNat m * -Q
      rw [hs]; lib_int⟩

theorem bmod_idem (a : Int) : bmod m (bmod m a) = bmod m a :=
  match bmod_spec hm a with
  | ⟨t, ht⟩ => by rw [ht, bmod_add_mul hm]; exact ht

theorem cong_of_bmod_eq {a b : Int} (h : bmod m a = bmod m b) : ∃ t : Int, a = b + Int.ofNat m * t :=
  match bmod_spec hm a, bmod_spec hm b with
  | ⟨s, hs⟩, ⟨t, ht⟩ => ⟨t - s, by
      have e : a + Int.ofNat m * s = b + Int.ofNat m * t := hs.symm.trans (h.trans ht)
      generalize Int.ofNat m = M at e ⊢
      have ea : a = (a + M * s) - M * s := by lib_int
      rw [ea, e]; lib_int⟩

/-- **Small nonnegative values are fixed.** -/
theorem bmod_ofNat {r : Nat} (h : 2 * r ≤ m) : bmod m (Int.ofNat r) = Int.ofNat r := by
  have e : emd m (Int.ofNat r) = r := md_of_lt hm (lt_of_two hm h)
  unfold bmod; rw [e, ble_of_le h]

/-- **Small negative values are fixed.** -/
theorem bmod_negSucc {n : Nat} (h : 2 * (n + 1) < m) : bmod m (Int.negSucc n) = Int.negSucc n := by
  have hn : n < m := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (Nat.le.intro (show n + 1 + (n + 1) = 2 * (n + 1) by lib_nat))) (Nat.le_of_lt h)
  have e1 : emd m (Int.negSucc n) = m - 1 - n := by
    show m - 1 - md m n = m - 1 - n; rw [md_of_lt hm hn]
  unfold bmod; rw [e1]
  match Nat.le.dest hn with
  | ⟨k, hk⟩ =>
    rw [sub_eq_of hk]
    subst hk
    match Nat.le.dest h with
    | ⟨j, hj⟩ =>
      have hk2 : n + 2 + j + (n + 1) = k + (n + 1) :=
        ((show n + 2 + j + (n + 1) = 2 * (n + 1) + 1 + j by lib_nat).trans hj).trans (show n + 1 + k = k + (n + 1) by lib_nat)
      have hk3 := add_cancel_r hk2
      subst hk3
      rw [ble_false_of_lt (show n + 1 + (n + 2 + j) < 2 * (n + 2 + j) from
        Nat.le.intro (show n + 1 + (n + 2 + j) + 1 + j = 2 * (n + 2 + j) by lib_nat))]
      show Int.ofNat n + 2 + Int.ofNat j - (Int.ofNat n + 1 + (Int.ofNat n + 2 + Int.ofNat j)) = -(Int.ofNat n + 1)
      lib_int

/-- **Range.** bmod m a is r with 2r ≤ m, or -(n+1) with 2(n+1) < m. -/
theorem bmod_range (a : Int) :
    (∃ r : Nat, bmod m a = Int.ofNat r ∧ 2 * r ≤ m) ∨ (∃ n : Nat, bmod m a = Int.negSucc n ∧ 2 * (n + 1) < m) := by
  have hl := emd_lt hm a
  unfold bmod
  generalize emd m a = r at hl ⊢
  cases hb : Nat.ble (2 * r) m
  · have hlt := lt_of_ble_false _ _ hb
    match Nat.le.dest hl with
    | ⟨k, hk⟩ =>
      subst hk
      match Nat.le.dest hlt with
      | ⟨j, hj⟩ =>
        have hr2 : k + 2 + j + (r + 1 + k) = r + (r + 1 + k) :=
          (show k + 2 + j + (r + 1 + k) = r + 1 + k + 1 + j + 1 + k by lib_nat).trans
            ((congrArg (fun z => z + 1 + k) hj).trans (show 2 * r + 1 + k = r + (r + 1 + k) by lib_nat))
        exact Or.inr ⟨k, by
          show Int.ofNat r - (Int.ofNat r + 1 + Int.ofNat k) = -(Int.ofNat k + 1)
          lib_int, by
          have hr3 := add_cancel_r hr2
          subst hr3
          exact Nat.le.intro (show 2 * (k + 1) + 1 + j = k + 2 + j + 1 + k by lib_nat)⟩
  · exact Or.inl ⟨r, rfl, le_of_ble _ _ hb⟩

/-- **Reduction through a multiple.** (a bmod (m c)) bmod m = a bmod m. -/
theorem bmod_bmod {c : Nat} (hc : 0 < m * c) (a : Int) : bmod m (bmod (m * c) a) = bmod m a :=
  match bmod_spec hc a with
  | ⟨t, ht⟩ => by
    rw [ht, show a + Int.ofNat (m * c) * t = a + Int.ofNat m * (Int.ofNat c * t) by
      show a + Int.ofNat m * Int.ofNat c * t = a + Int.ofNat m * (Int.ofNat c * t); lib_int]
    exact bmod_add_mul hm a _

end

end LibAccBMod

#print axioms LibAccBMod.emd_spec
#print axioms LibAccBMod.emd_unique
#print axioms LibAccBMod.emd_add_mul
#print axioms LibAccBMod.bmod_spec
#print axioms LibAccBMod.bmod_idem
#print axioms LibAccBMod.cong_of_bmod_eq
#print axioms LibAccBMod.bmod_ofNat
#print axioms LibAccBMod.bmod_negSucc
#print axioms LibAccBMod.bmod_range
#print axioms LibAccBMod.bmod_bmod

#print axioms LibAccBMod.ble_true
#print axioms LibAccBMod.ble_false
#print axioms LibAccBMod.ble_of_le
#print axioms LibAccBMod.ble_false_of_lt
#print axioms LibAccBMod.le_of_ble
#print axioms LibAccBMod.lt_of_ble_false
#print axioms LibAccBMod.add_cancel_r
#print axioms LibAccBMod.sub_cancel
#print axioms LibAccBMod.sub_eq_of
#print axioms LibAccBMod.lt_of_two
#print axioms LibAccBMod.emd_lt
#print axioms LibAccBMod.bmod_add_mul
