/-
  lib/acc/AccDigitsP.lean — T46 shared library, P vs NP cell 5' (round 264, route (ii) for prime powers p^j): base-p
  digits for a prime p = k + 1, the p-analogue of AccDigits. digP k i n is the i-th base-p digit of n;
  C(n, p^i) ≡ digP k i n (mod p) by AccLucasP.lucasP (chp_pow_dig, mdp_ch_pow); n ≢ 0 (mod p^j) iff some digit below
  j is nonzero (mdp_pow_nz), and this OR equals the OR over i < j of nzN (md p C(n, p^i)) (dgsP_eq). So a MOD p^j gate
  is decided by the j MOD p tests on the counts C(n, p^i), i < j.
    digP, posP, digP_lt, cgp_md, chp_pow_dig, mdp_ch_pow, anyDigP, nzp_split, mdp_pow_nz, anyDigP_top, dgsP, dgsP_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLucasP
import lib.acc.AccDigits
import lib.acc.AccAllVp

namespace LibAccDigitsP
open LibMod LibAccBinom LibAccLucas3 LibAccLucas LibAccMod9 LibAccLucasP LibAccDigits

def digP (k : Nat) : Nat → Nat → Nat
  | 0, n => md (k + 1) n
  | i + 1, n => digP k i (dv (k + 1) n)

theorem posP (k : Nat) : 0 < k + 1 := Nat.zero_lt_succ k

theorem digP_lt (k : Nat) : ∀ i n, digP k i n < k + 1
  | 0, n => md_lt (posP k) n
  | i + 1, n => digP_lt k i (dv (k + 1) n)

/-- a number ≡ d (mod p) with d < p has remainder d. -/
theorem cgp_md (k x d : Nat) (hd : d < k + 1) (h : CgP (k + 1) x d) : md (k + 1) x = d :=
  match h with
  | ⟨u, v, e⟩ => by
    have a : md (k + 1) (x + (k + 1) * u) = md (k + 1) x := md_add_mul (posP k) x u
    have b : md (k + 1) (d + (k + 1) * v) = d := (md_unique hd (show d + (k + 1) * v = (k + 1) * v + d by lib_nat)).1
    rw [← a, e, b]

/-- **C(n, p^i) ≡ i-th base-p digit of n (mod p).** -/
theorem chp_pow_dig (k : Nat) (hp : LibZp.Prime1 k) : ∀ i n, CgP (k + 1) (ch n ((k + 1) ^ i)) (digP k i n)
  | 0, n => by
    show CgP (k + 1) (ch n 1) (md (k + 1) n)
    rw [ch_one]
    have sn := spec (k + 1) n
    exact ⟨0, dv (k + 1) n, by
      generalize dv (k + 1) n = a at sn ⊢; generalize md (k + 1) n = r at sn ⊢; rw [sn]; lib_nat⟩
  | i + 1, n => by
    show CgP (k + 1) (ch n ((k + 1) ^ i * (k + 1))) (digP k i (dv (k + 1) n))
    have sn := spec (k + 1) n
    have hr := md_lt (posP k) n
    have e : (k + 1) ^ i * (k + 1) = (k + 1) * (k + 1) ^ i + 0 := by rw [Nat.mul_comm]; rfl
    rw [e]
    generalize dv (k + 1) n = a at sn ⊢
    generalize md (k + 1) n = r at sn hr
    rw [sn]
    have L := lucasP k hp r 0 hr (posP k) a ((k + 1) ^ i)
    rw [ch_zero_r, Nat.mul_one] at L
    exact cgp_trans L (chp_pow_dig k hp i a)

theorem mdp_ch_pow (k : Nat) (hp : LibZp.Prime1 k) (i n : Nat) : md (k + 1) (ch n ((k + 1) ^ i)) = digP k i n :=
  cgp_md k _ _ (digP_lt k i n) (chp_pow_dig k hp i n)

def anyDigP (k : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | j + 1, n => nzN (md (k + 1) n) || anyDigP k j (dv (k + 1) n)

theorem nzp_split (k t r : Nat) (hr : r < k + 1) : nzN ((k + 1) * t + r) = (nzN r || nzN t) :=
  match r, t with
  | 0, 0 => rfl
  | 0, t + 1 => by rw [show (k + 1) * (t + 1) + 0 = ((k + 1) * t + k) + 1 by lib_nat]; rfl
  | r + 1, t => by rw [show (k + 1) * t + (r + 1) = ((k + 1) * t + r) + 1 by rfl]; rfl

/-- **n ≢ 0 (mod p^j) iff some base-p digit below j is nonzero.** -/
theorem mdp_pow_nz (k : Nat) : ∀ j n, nzN (md ((k + 1) ^ j) n) = anyDigP k j n
  | 0, n => by
    show nzN (md 1 n) = false
    rw [(md_unique (Nat.lt_succ_self 0) (show n = 1 * n + 0 by lib_nat)).1]; rfl
  | j + 1, n => by
    show nzN (md ((k + 1) ^ j * (k + 1)) n) = (nzN (md (k + 1) n) || anyDigP k j (dv (k + 1) n))
    have hp : 0 < (k + 1) ^ j := LibAccAllVp.powP_pos (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) j
    have ih := mdp_pow_nz k j (dv (k + 1) n)
    have sn := spec (k + 1) n
    have hr := md_lt (posP k) n
    generalize dv (k + 1) n = a at sn ih ⊢
    generalize md (k + 1) n = r at sn hr ⊢
    have sa := spec ((k + 1) ^ j) a
    have ht := md_lt hp a
    rw [← ih]
    generalize dv ((k + 1) ^ j) a = q at sa
    generalize md ((k + 1) ^ j) a = t at sa ht ⊢
    have hlt : (k + 1) * t + r < (k + 1) ^ j * (k + 1) := by
      have h1 : (t + 1) * (k + 1) ≤ (k + 1) ^ j * (k + 1) := Nat.mul_le_mul_right (k + 1) ht
      have h2 : (k + 1) * t + r < (t + 1) * (k + 1) := by
        rw [show (t + 1) * (k + 1) = (k + 1) * t + (k + 1) by lib_nat]; exact Nat.add_lt_add_left hr _
      exact Nat.lt_of_lt_of_le h2 h1
    have hn : n = (k + 1) ^ j * (k + 1) * q + ((k + 1) * t + r) := by
      rw [sn, sa]; generalize (k + 1) ^ j = P; lib_nat
    rw [(md_unique hlt hn).1]
    exact nzp_split k t r hr

/-- the same OR, peeled from the top digit. -/
theorem anyDigP_top (k : Nat) : ∀ j n, anyDigP k (j + 1) n = (anyDigP k j n || nzN (digP k j n))
  | 0, n => by
    show (nzN (md (k + 1) n) || false) = (false || nzN (md (k + 1) n))
    cases nzN (md (k + 1) n) <;> rfl
  | j + 1, n => by
    show (nzN (md (k + 1) n) || anyDigP k (j + 1) (dv (k + 1) n)) =
      ((nzN (md (k + 1) n) || anyDigP k j (dv (k + 1) n)) || nzN (digP k j (dv (k + 1) n)))
    rw [anyDigP_top k j (dv (k + 1) n), or_assoc']

/-- OR over i < j of "C(n, p^i) ≢ 0 (mod p)". -/
def dgsP (k : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | j + 1, n => dgsP k j n || nzN (md (k + 1) (ch n ((k + 1) ^ j)))

/-- **A MOD p^j test is the OR of the j MOD p tests on C(n, p^i).** -/
theorem dgsP_eq (k : Nat) (hp : LibZp.Prime1 k) : ∀ j n, nzN (md ((k + 1) ^ j) n) = dgsP k j n
  | 0, n => mdp_pow_nz k 0 n
  | j + 1, n => by
    rw [mdp_pow_nz, anyDigP_top, ← mdp_pow_nz k j n, dgsP_eq k hp j n]
    show (dgsP k j n || nzN (digP k j n)) = (dgsP k j n || nzN (md (k + 1) (ch n ((k + 1) ^ j))))
    rw [mdp_ch_pow k hp]

end LibAccDigitsP

#print axioms LibAccDigitsP.posP
#print axioms LibAccDigitsP.digP_lt
#print axioms LibAccDigitsP.cgp_md
#print axioms LibAccDigitsP.chp_pow_dig
#print axioms LibAccDigitsP.mdp_ch_pow
#print axioms LibAccDigitsP.nzp_split
#print axioms LibAccDigitsP.mdp_pow_nz
#print axioms LibAccDigitsP.anyDigP_top
#print axioms LibAccDigitsP.dgsP_eq
