/-
  lib/acc/AccSymMeet.lean — T46 shared library (P vs NP cell 5' round 1698, route (v3a)). A symmetric function of
  degree < p^j on the Boolean cube, evaluated as f(c) = Σ_i a_i C(c, i) at the weight c, is periodic mod p in c with
  period p^j (C_per, from Lucas: C(p^j + c, i) ≡ C(c, i) for i < p^j; symF_per, symF_per_mul). Hence for k coprime
  to p, the value f(0) mod p is attained at a weight c ≤ k p^j in every residue class e mod k (sym_meets): a
  low-degree symmetric F_p-valued function that is nonzero at weight 0 is nonzero in every weight class mod k.
    C_per, symF, symF_per, symF_per_mul, sym_meets
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLucasC

namespace LibAccSymMeet
open LibMod LibBinom LibZp LibAccLucasA LibAccLucasB LibAccLucasC

variable {k : Nat} (hp : Prime1 k)

include hp in
/-- C(p^j + c, i) ≡ C(c, i) (mod p) for i < p^j. -/
theorem C_per (j c i : Nat) (hi : i < pp (k + 1) j) : md (k + 1) (C (pp (k + 1) j + c) i) = md (k + 1) (C c i) := by
  rw [lucas_pp hp j c i, shiftBy_lt (C c) (pp (k + 1) j) i hi]
  rfl

/-- Σ_t a_t C(c, i + t). -/
def symF : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | a :: as, i, c => a * C c i + symF as (i + 1) c

include hp in
theorem symF_per (j c : Nat) : ∀ (as : List Nat) (i : Nat), i + as.length ≤ pp (k + 1) j →
    md (k + 1) (symF as i (pp (k + 1) j + c)) = md (k + 1) (symF as i c)
  | [], _, _ => rfl
  | a :: as, i, h => by
    have hn : 0 < k + 1 := Nat.succ_pos k
    have hi : i < pp (k + 1) j := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos as.length)) h
    have h' : i + 1 + as.length ≤ pp (k + 1) j := by
      rw [Nat.add_assoc, Nat.add_comm 1]; exact h
    show md (k + 1) (a * C (pp (k + 1) j + c) i + symF as (i + 1) (pp (k + 1) j + c)) =
      md (k + 1) (a * C c i + symF as (i + 1) c)
    rw [md_add hn, ← md_mul_r hn, C_per hp j c i hi, md_mul_r hn, symF_per j c as (i + 1) h', ← md_add hn]

include hp in
theorem symF_per_mul (j c : Nat) (as : List Nat) (i : Nat) (h : i + as.length ≤ pp (k + 1) j) :
    ∀ t, md (k + 1) (symF as i (pp (k + 1) j * t + c)) = md (k + 1) (symF as i c)
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]
  | t + 1 => by
    rw [show pp (k + 1) j * (t + 1) + c = pp (k + 1) j + (pp (k + 1) j * t + c) by
      rw [Nat.mul_succ, Nat.add_comm (pp (k + 1) j * t) (pp (k + 1) j), Nat.add_assoc]]
    rw [symF_per hp j _ as i h, symF_per_mul j c as i h t]

theorem mul_assoc' (a b : Nat) : ∀ c, a * (b * c) = a * b * c
  | 0 => rfl
  | c + 1 => by
    show a * (b * c + b) = a * b * c + a * b
    rw [Nat.left_distrib, mul_assoc' a b c]

theorem mul_lt_l (a b : Nat) (h : a < b) : ∀ c, 0 < c → c * a < c * b
  | c + 1, _ => by
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left c (Nat.le_of_lt h)) h

include hp in
/-- **every residue class mod m is met with the weight-0 value.** -/
theorem sym_meets (j : Nat) (as : List Nat) (h : as.length ≤ pp (k + 1) j) (m : Nat) (hm : 0 < m)
    (hc : ∀ d, d ∣ pp (k + 1) j → d ∣ m → d = 1) (e : Nat) :
    ∃ c, c < pp (k + 1) j * m ∧ md m c = md m e ∧ md (k + 1) (symF as 0 c) = md (k + 1) (symF as 0 0) := by
  obtain ⟨s, hs⟩ := LibCRT.inv_mod hm hc
  refine ⟨pp (k + 1) j * md m (s * e), ?_, ?_, ?_⟩
  · exact mul_lt_l _ _ (md_lt hm _) _ (pp_pos (Nat.succ_pos k) j)
  · have e2 : pp (k + 1) j * (s * e) = pp (k + 1) j * s * e := mul_assoc' _ _ _
    rw [md_mul_r hm, e2, md_mul hm, hs, ← md_mul hm, Nat.one_mul]
  · have := symF_per_mul hp j 0 as 0 (by rw [Nat.zero_add]; exact h) (md m (s * e))
    rw [Nat.add_zero] at this; exact this

end LibAccSymMeet

#print axioms LibAccSymMeet.C_per
#print axioms LibAccSymMeet.symF_per
#print axioms LibAccSymMeet.symF_per_mul
#print axioms LibAccSymMeet.mul_assoc'
#print axioms LibAccSymMeet.mul_lt_l
#print axioms LibAccSymMeet.sym_meets
