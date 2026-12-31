/-
  lib/WilsonFF.lean — T46 shared library, cycle 247: Wilson's theorem for a general finite field.

  Finite field data (LibFFSum: integral domain, els duplicate-free and exhaustive, |els| = n + 2, nonzero x satisfy x^(n+1) = 1):
    xq1 n            coefficient list of X^(n+1) − 1
    ev_xq1, lead_xq1
    factor_units     for all x: x^(n+1) − 1 = Π_{a ≠ 0} (x − a)
    wilson_ff        Π_{a ≠ 0} a = −(−1)^(n+1)
    wilson_odd       q odd (n + 1 = 2m): Π_{a ≠ 0} a = −1
  (lib/Wilson covers only ℤ/p; here all finite field data such as 𝔽_{p²}.)
  Lean 4 core only, no axioms.
-/
import lib.FFSum
import lib.Wilson
import lib.Euler

namespace LibWilsonFF
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibPolyFactor LibLegSum

section
variable {R : Type} (K : CRing R)

def zo : Nat → List R
  | 0 => [K.one]
  | n + 1 => K.zero :: zo n

def xq1 (n : Nat) : List R := K.neg K.one :: zo K n

theorem ev_zo (x : R) : ∀ n, ev K (zo K n) x = pw K x n
  | 0 => by show K.add K.one (K.mul x K.zero) = K.one; lib_ring
  | n + 1 => by
    show K.add K.zero (K.mul x (ev K (zo K n) x)) = K.mul (pw K x n) x
    rw [ev_zo x n]; lib_ring

theorem ev_xq1 (x : R) (n : Nat) : ev K (xq1 K n) x = K.add (K.neg K.one) (pw K x (n + 1)) := by
  show K.add (K.neg K.one) (K.mul x (ev K (zo K n) x)) = K.add (K.neg K.one) (K.mul (pw K x n) x)
  rw [ev_zo]; lib_ring

theorem zo_cons : ∀ n, ∃ d p, zo K n = d :: p
  | 0 => ⟨K.one, [], rfl⟩
  | n + 1 => ⟨K.zero, zo K n, rfl⟩

theorem lead_skip (c : R) (n : Nat) : lead K (c :: zo K n) = lead K (zo K n) := by
  obtain ⟨d, p, e⟩ := zo_cons K n
  rw [e]; rfl

theorem lead_zo : ∀ n, lead K (zo K n) = K.one
  | 0 => rfl
  | n + 1 => by show lead K (K.zero :: zo K n) = K.one; rw [lead_skip]; exact lead_zo n

theorem lead_xq1 (n : Nat) : lead K (xq1 K n) = K.one := by
  show lead K (K.neg K.one :: zo K n) = K.one
  rw [lead_skip]; exact lead_zo K n

theorem len_zo : ∀ n, (zo K n).length = n + 1
  | 0 => rfl
  | n + 1 => by show (zo K n).length + 1 = n + 1 + 1; rw [len_zo n]
end

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one)

include hK hd hall hlen hfer in
theorem factor_units (x : R) :
    K.add (K.neg K.one) (pw K x (n + 1)) = prodX K x (units K els) := by
  rw [← ev_xq1]
  refine factor_all K hK (units K els) (xq1 K n) (dist_filt _ hd) ?_ (lead_xq1 K n) ?_ x
  · show (zo K n).length + 1 = (units K els).length + 1
    rw [len_zo, len_units K els hd hall n hlen]
  · intro r hr
    have hr0 : r ≠ K.zero := by
      have := (mem_filt hr).2
      intro e; rw [e, decide_eq_true rfl] at this; exact Bool.noConfusion this
    rw [ev_xq1, hfer r hr0]; lib_ring

include hK hd hall hlen hfer in
/-- **Π_{a ≠ 0} a = −(−1)^(n+1).** -/
theorem wilson_ff : LibWilson.prodL K (units K els) = K.neg (pw K (K.neg K.one) (n + 1)) := by
  have e := factor_units K hK els hd hall n hlen hfer K.zero
  rw [LibWilson.prodX_zero, len_units K els hd hall n hlen,
    show pw K K.zero (n + 1) = K.zero from (show K.mul (pw K K.zero n) K.zero = K.zero by lib_ring)] at e
  have s2 : K.mul (pw K (K.neg K.one) (n + 1)) (pw K (K.neg K.one) (n + 1)) = K.one := by
    have h := LibWilson.pw_neg_one_even K (n + 1)
    rw [show 2 * (n + 1) = (n + 1) + (n + 1) by lib_nat, LibEuler.pw_add_r] at h; exact h
  generalize pw K (K.neg K.one) (n + 1) = s at e s2 ⊢
  generalize LibWilson.prodL K (units K els) = P at e ⊢
  have : P = K.mul (K.mul s s) P := by rw [s2]; lib_ring
  rw [this, show K.mul (K.mul s s) P = K.mul s (K.mul s P) by lib_ring, ← e]; lib_ring

include hK hd hall hlen hfer in
/-- **q odd: Π_{a ≠ 0} a = −1.** -/
theorem wilson_odd (m : Nat) (hm : n + 1 = 2 * m) : LibWilson.prodL K (units K els) = K.neg K.one := by
  rw [wilson_ff K hK els hd hall n hlen hfer, hm, LibWilson.pw_neg_one_even]

end LibWilsonFF

#print axioms LibWilsonFF.ev_xq1
#print axioms LibWilsonFF.lead_xq1
#print axioms LibWilsonFF.factor_units
#print axioms LibWilsonFF.wilson_ff
#print axioms LibWilsonFF.wilson_odd

#print axioms LibWilsonFF.ev_zo
#print axioms LibWilsonFF.zo_cons
#print axioms LibWilsonFF.lead_skip
#print axioms LibWilsonFF.lead_zo
#print axioms LibWilsonFF.len_zo
