/-
  lib/acc/AccFieldCost44.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F44: the bit bound of the
  whole closed table cost (the right side of lf_closed, AccFieldCost40)
      rhs = 2(V + 1)·P + (S·(L·bnd Gm C V' UX X) + S·UX + (3(q − 1) + 5)·(S·Nn))
  from bit bounds of its pieces (P, S ≤ 2^s, V + 1 ≤ 2^v, L ≤ 2^l, Gm ≤ 2^g, C ≤ 2^c, UX ≤ 2^u, X ≤ 2^x,
  V' + 2 ≤ 2^w, q ≤ 2^q', Nn ≤ 2^m):
      rhs ≤ 2^(Zt + 3),  Zt = (1+v+s) + (s+l+g+c+u+x+w+3) + (s+u) + (q'+3+s+m)                    (rhs_bits)
  With UX from ux_bits (AccFieldCost43), S from pf_lt (AccFieldCost29) and Nn from nn_le (AccFieldCost39), Zt is
  explicit; Zt + 3 ≤ n' then gives the build cost ≤ 2^n' of sat_save_pow.
    two_le, le_sum, three_add, rhs, bnd_bits, rhs_bits
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost43

namespace LibAccFieldCost44
open LibAccFieldCost32 LibAccFieldCost42 LibAccFieldCost23

theorem two_le (n : Nat) : 2 ≤ 2 ^ (n + 1) := by
  show 2 ≤ 2 ^ n * 2
  exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul 2).symm) (Nat.mul_le_mul_right 2 (pow2_mono (Nat.zero_le n)))

theorem le_sum {a b c : Nat} (h : c = a + b) : a ≤ c := by rw [h]; exact Nat.le_add_right a b

theorem three_add {y q : Nat} (h : y ≤ 2 ^ q) : 3 * y + 5 ≤ 2 ^ (q + 3) := by
  have h1 : 1 ≤ 2 ^ q := pow2_mono (Nat.zero_le q)
  show 3 * y + 5 ≤ 2 ^ q * 2 * 2 * 2
  have e : 2 ^ q * 2 * 2 * 2 = 3 * 2 ^ q + 5 * 2 ^ q := by generalize 2 ^ q = z; lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.mul_le_mul_left 3 h)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 5).symm) (Nat.mul_le_mul_left 5 h1))

/-- the right side of lf_closed. -/
def rhs (Vl P S L Gm C V UX X q Nn : Nat) : Nat :=
  2 * (Vl + 1) * P + (S * (L * bnd Gm C V UX X) + S * UX + (3 * (q - 1) + 5) * (S * Nn))

theorem bnd_bits {Gm C V UX X g c u x w : Nat} (hg : Gm ≤ 2 ^ g) (hc : C ≤ 2 ^ c) (hu : UX ≤ 2 ^ u) (hx : X ≤ 2 ^ x)
    (hw : V + 2 ≤ 2 ^ w) : bnd Gm C V UX X ≤ 2 ^ (g + c + u + x + w + 3) := by
  unfold bnd
  have h1 : X * (V + 2) + 2 ≤ 2 ^ (x + w + 1 + 1) :=
    b_add (b_mono (b_mul hx hw) (Nat.le_succ _)) (two_le (x + w))
  have h2 : UX * (X * (V + 2) + 2) ≤ 2 ^ (u + (x + w + 1 + 1)) := b_mul hu h1
  have h3 : Gm * C ≤ 2 ^ (g + c) := b_mul hg hc
  have e1 : g + c + u + x + w + 2 = (g + c) + (u + x + w + 2) := by lib_nat
  have e2 : g + c + u + x + w + 2 = (u + (x + w + 1 + 1)) + (g + c) := by lib_nat
  exact b_add (b_mono h3 (le_sum e1)) (b_mono h2 (le_sum e2))

/-- **The bit bound of the closed table cost.** -/
theorem rhs_bits (Vl P S L Gm C V UX X q Nn v s l g c u x w q' m : Nat)
    (hV : Vl + 1 ≤ 2 ^ v) (hP : P ≤ 2 ^ s) (hS : S ≤ 2 ^ s) (hL : L ≤ 2 ^ l) (hg : Gm ≤ 2 ^ g) (hc : C ≤ 2 ^ c)
    (hu : UX ≤ 2 ^ u) (hx : X ≤ 2 ^ x) (hw : V + 2 ≤ 2 ^ w) (hq : q ≤ 2 ^ q') (hN : Nn ≤ 2 ^ m) :
    rhs Vl P S L Gm C V UX X q Nn ≤
      2 ^ ((1 + v + s) + (s + l + g + c + u + x + w + 3) + (s + u) + (q' + 3 + s + m) + 3) := by
  unfold rhs
  have t1 : 2 * (Vl + 1) * P ≤ 2 ^ (1 + v + s) := b_mul (b_mul (Nat.le_refl 2) hV) hP
  have t2 : S * (L * bnd Gm C V UX X) ≤ 2 ^ (s + l + g + c + u + x + w + 3) := by
    have h := b_mul hS (b_mul hL (bnd_bits hg hc hu hx hw))
    refine b_mono h (Nat.le_of_eq ?_); lib_nat
  have t3 : S * UX ≤ 2 ^ (s + u) := b_mul hS hu
  have t4 : (3 * (q - 1) + 5) * (S * Nn) ≤ 2 ^ (q' + 3 + s + m) := by
    have h := b_mul (three_add (Nat.le_trans (Nat.sub_le q 1) hq)) (b_mul hS hN)
    refine b_mono h (Nat.le_of_eq ?_); lib_nat
  generalize hZ : (1 + v + s) + (s + l + g + c + u + x + w + 3) + (s + u) + (q' + 3 + s + m) = Z
  have z1 : 1 + v + s ≤ Z := le_sum (a := 1 + v + s) (b := (s + l + g + c + u + x + w + 3) + (s + u) + (q' + 3 + s + m))
    (by rw [← hZ]; lib_nat)
  have z2 : s + l + g + c + u + x + w + 3 ≤ Z := le_sum (b := (1 + v + s) + (s + u) + (q' + 3 + s + m))
    (by rw [← hZ]; lib_nat)
  have z3 : s + u ≤ Z := le_sum (b := (1 + v + s) + (s + l + g + c + u + x + w + 3) + (q' + 3 + s + m))
    (by rw [← hZ]; lib_nat)
  have z4 : q' + 3 + s + m ≤ Z := le_sum (b := (1 + v + s) + (s + l + g + c + u + x + w + 3) + (s + u))
    (by rw [← hZ]; lib_nat)
  have a := b_add (b_mono t2 z2) (b_mono t3 z3)
  have b := b_add a (b_mono t4 (Nat.le_trans z4 (Nat.le_succ Z)))
  exact b_add (b_mono t1 (Nat.le_trans z1 (Nat.le_trans (Nat.le_succ Z) (Nat.le_succ (Z + 1))))) b

end LibAccFieldCost44

#print axioms LibAccFieldCost44.two_le
#print axioms LibAccFieldCost44.le_sum
#print axioms LibAccFieldCost44.three_add
#print axioms LibAccFieldCost44.bnd_bits
#print axioms LibAccFieldCost44.rhs_bits
