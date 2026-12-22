/-
  lib/acc/AccChPer.lean — T46 shared library, P vs NP cell 5' (round 274, W37 operation tool (e): the general form behind
  the symmetric depth-2 MOD_6 certificates of work/certs/w37e/symd2.py). Designed to avoid W33 (accepting side × composite
  modulus) and W8 (degree): the obstruction is the digit structure of binomials, not degree. **Lucas periodicity**: for a
  prime p and j < p^a, C(w + p^a·t, j) ≡ C(w, j) (mod p) (chp_shift). Hence every count of size-≤K subsets modulo p
  is periodic in the weight with period p^a once K < p^a — the reason the certificates force a target-1 row to 0 in
  both CRT components.
    lt_dv, chp_shift
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDigitsP

namespace LibAccChPer
open LibMod LibAccBinom LibAccLucas3 LibAccLucas LibAccLucasP LibAccDigitsP

/-- j < p^(a+1) ⇒ j div p < p^a. -/
theorem lt_dv (k a j : Nat) (hj : j < (k + 1) ^ (a + 1)) : dv (k + 1) j < (k + 1) ^ a :=
  match Nat.decLt (dv (k + 1) j) ((k + 1) ^ a) with
  | isTrue h => h
  | isFalse h => by
    have h1 : (k + 1) ^ a ≤ dv (k + 1) j := Nat.le_of_not_lt h
    have sj := spec (k + 1) j
    have h2 : (k + 1) ^ a * (k + 1) ≤ j := by
      refine Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right (k + 1) h1) (Nat.le_of_eq (Nat.mul_comm _ _))) ?_
      have h3 : (k + 1) * dv (k + 1) j ≤ (k + 1) * dv (k + 1) j + md (k + 1) j := Nat.le_add_right _ _
      rw [← sj] at h3
      exact h3
    exact absurd (Nat.lt_of_le_of_lt h2 hj) (Nat.lt_irrefl _)

/-- **Lucas periodicity: C(w + p^a·t, j) ≡ C(w, j) (mod p) for j < p^a.** -/
theorem chp_shift (k : Nat) (hp : LibZp.Prime1 k) :
    ∀ a w t j, j < (k + 1) ^ a → CgP (k + 1) (ch (w + (k + 1) ^ a * t) j) (ch w j)
  | 0, w, t, j, hj => by
    have e : j = 0 := match j, hj with
      | 0, _ => rfl
      | j + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero j)
    rw [e, ch_zero_r, ch_zero_r]; exact cgp_refl _ _
  | a + 1, w, t, j, hj => by
    have hB := lt_dv k a j hj
    have sw := spec (k + 1) w
    have sj := spec (k + 1) j
    have hr := md_lt (posP k) w
    have hs := md_lt (posP k) j
    generalize dv (k + 1) w = A at sw
    generalize md (k + 1) w = r at sw hr
    generalize dv (k + 1) j = B at sj hB
    generalize md (k + 1) j = s at sj hs
    have e : w + (k + 1) ^ (a + 1) * t = (k + 1) * (A + (k + 1) ^ a * t) + r := by
      rw [sw]
      show (k + 1) * A + r + (k + 1) ^ a * (k + 1) * t = (k + 1) * (A + (k + 1) ^ a * t) + r
      generalize (k + 1) ^ a = Q; lib_nat
    rw [e, sj, sw]
    exact cgp_trans (lucasP k hp r s hr hs _ B)
      (cgp_trans (cgp_mul _ (chp_shift k hp a A t B hB)) (cgp_symm (lucasP k hp r s hr hs A B)))

end LibAccChPer

#print axioms LibAccChPer.lt_dv
#print axioms LibAccChPer.chp_shift
