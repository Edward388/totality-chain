/-
  lib/acc/AccDigits.lean — T46 shared library, P vs NP cell 5' (round 246, route (ii) for moduli 3^j): base-3 digits.
  dig i n is the i-th base-3 digit of n; C(n, 3^i) ≡ dig i n (mod 3) by Lucas (ch_pow_dig, md3_ch_pow:
  md 3 (C(n, 3^i)) = dig i n); n ≢ 0 (mod 3^j) iff some digit below j is nonzero (md_pow_nz: nzN (md (3^j) n) =
  anyDig j n), and the same OR taken from the top (anyDig_top) equals the OR of nzN (md 3 C(n, 3^i)) over i < j
  (dgs_eq). So a MOD 3^j gate is decided by the j MOD 3 tests on the counts C(n, 3^i), i < j.
    dig, dig_lt, cg_md, ch_pow_dig, md3_ch_pow, anyDig, nz_split, md_pow_nz, anyDig_top, dgs, dgs_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLucas
import lib.acc.AccMod9

namespace LibAccDigits
open LibMod LibAccBinom LibAccLucas3 LibAccLucas LibAccMod9

def dig : Nat → Nat → Nat
  | 0, n => md 3 n
  | i + 1, n => dig i (dv 3 n)

theorem h3 : 0 < 3 := Nat.zero_lt_succ 2

theorem dig_lt : ∀ i n, dig i n < 3
  | 0, n => md_lt h3 n
  | i + 1, n => dig_lt i (dv 3 n)

/-- a number ≡ d (mod 3) with d < 3 has remainder d. -/
theorem cg_md (x d : Nat) (hd : d < 3) (h : Cg3 x d) : md 3 x = d :=
  match h with
  | ⟨u, v, e⟩ => by
    have a : md 3 (x + 3 * u) = md 3 x := md_add_mul h3 x u
    have b : md 3 (d + 3 * v) = d := (md_unique hd (show d + 3 * v = 3 * v + d by lib_nat)).1
    rw [← a, e, b]

/-- **C(n, 3^i) ≡ i-th base-3 digit of n (mod 3).** -/
theorem ch_pow_dig : ∀ i n, Cg3 (ch n (3 ^ i)) (dig i n)
  | 0, n => by
    show Cg3 (ch n 1) (md 3 n)
    rw [ch_one]
    have sn := spec 3 n
    exact ⟨0, dv 3 n, by generalize dv 3 n = a at sn ⊢; generalize md 3 n = r at sn ⊢; rw [sn]; lib_nat⟩
  | i + 1, n => by
    show Cg3 (ch n (3 ^ i * 3)) (dig i (dv 3 n))
    have sn := spec 3 n
    have hr := md_lt h3 n
    have e : 3 ^ i * 3 = 3 * 3 ^ i + 0 := by rw [Nat.mul_comm]; rfl
    rw [e]
    generalize dv 3 n = a at sn ⊢
    generalize md 3 n = r at sn hr
    rw [sn]
    have L := lucas r 0 hr h3 a (3 ^ i)
    rw [ch_zero_r, Nat.mul_one] at L
    exact cg_trans L (ch_pow_dig i a)

theorem md3_ch_pow (i n : Nat) : md 3 (ch n (3 ^ i)) = dig i n :=
  cg_md _ _ (dig_lt i n) (ch_pow_dig i n)

def anyDig : Nat → Nat → Bool
  | 0, _ => false
  | j + 1, n => nzN (md 3 n) || anyDig j (dv 3 n)

theorem nz_split (t r : Nat) (hr : r < 3) : nzN (3 * t + r) = (nzN r || nzN t) :=
  match r, hr, t with
  | 0, _, 0 => rfl
  | 0, _, t + 1 => by rw [show 3 * (t + 1) + 0 = (3 * t + 2) + 1 by lib_nat]; rfl
  | 1, _, t => by rw [show 3 * t + 1 = (3 * t) + 1 by rfl]; rfl
  | 2, _, t => by rw [show 3 * t + 2 = (3 * t + 1) + 1 by rfl]; rfl
  | r + 3, h, _ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 r))

/-- **n ≢ 0 (mod 3^j) iff some base-3 digit below j is nonzero.** -/
theorem md_pow_nz : ∀ j n, nzN (md (3 ^ j) n) = anyDig j n
  | 0, n => by
    show nzN (md 1 n) = false
    rw [(md_unique (Nat.lt_succ_self 0) (show n = 1 * n + 0 by lib_nat)).1]; rfl
  | j + 1, n => by
    show nzN (md (3 ^ j * 3) n) = (nzN (md 3 n) || anyDig j (dv 3 n))
    have hp : 0 < 3 ^ j := LibAccSurjCount.pow3_pos j
    have ih := md_pow_nz j (dv 3 n)
    have sn := spec 3 n
    have hr := md_lt h3 n
    generalize dv 3 n = a at sn ih ⊢
    generalize md 3 n = r at sn hr ⊢
    have sa := spec (3 ^ j) a
    have ht := md_lt hp a
    rw [← ih]
    generalize dv (3 ^ j) a = q at sa
    generalize md (3 ^ j) a = t at sa ht ⊢
    have hlt : 3 * t + r < 3 ^ j * 3 := by
      have h1 : (t + 1) * 3 ≤ 3 ^ j * 3 := Nat.mul_le_mul_right 3 ht
      have h2 : 3 * t + r < (t + 1) * 3 := by
        rw [show (t + 1) * 3 = 3 * t + 3 by lib_nat]; exact Nat.add_lt_add_left hr _
      exact Nat.lt_of_lt_of_le h2 h1
    have hn : n = 3 ^ j * 3 * q + (3 * t + r) := by rw [sn, sa]; generalize 3 ^ j = P; lib_nat
    rw [(md_unique hlt hn).1]
    exact nz_split t r hr

theorem or_assoc' (a b c : Bool) : (a || (b || c)) = ((a || b) || c) := by
  cases a <;> cases b <;> rfl

/-- the same OR, peeled from the top digit. -/
theorem anyDig_top : ∀ j n, anyDig (j + 1) n = (anyDig j n || nzN (dig j n))
  | 0, n => by
    show (nzN (md 3 n) || false) = (false || nzN (md 3 n))
    cases nzN (md 3 n) <;> rfl
  | j + 1, n => by
    show (nzN (md 3 n) || anyDig (j + 1) (dv 3 n)) = ((nzN (md 3 n) || anyDig j (dv 3 n)) || nzN (dig j (dv 3 n)))
    rw [anyDig_top j (dv 3 n), or_assoc']

/-- OR over i < j of "C(n, 3^i) ≢ 0 (mod 3)". -/
def dgs : Nat → Nat → Bool
  | 0, _ => false
  | j + 1, n => dgs j n || nzN (md 3 (ch n (3 ^ j)))

/-- **A MOD 3^j test is the OR of the j MOD 3 tests on C(n, 3^i).** -/
theorem dgs_eq : ∀ j n, nzN (md (3 ^ j) n) = dgs j n
  | 0, n => md_pow_nz 0 n
  | j + 1, n => by
    rw [md_pow_nz, anyDig_top, ← md_pow_nz j n, dgs_eq j n]
    show (dgs j n || nzN (dig j n)) = (dgs j n || nzN (md 3 (ch n (3 ^ j))))
    rw [md3_ch_pow]

end LibAccDigits

#print axioms LibAccDigits.h3
#print axioms LibAccDigits.dig_lt
#print axioms LibAccDigits.cg_md
#print axioms LibAccDigits.ch_pow_dig
#print axioms LibAccDigits.md3_ch_pow
#print axioms LibAccDigits.nz_split
#print axioms LibAccDigits.md_pow_nz
#print axioms LibAccDigits.or_assoc'
#print axioms LibAccDigits.anyDig_top
#print axioms LibAccDigits.dgs_eq
