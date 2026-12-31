/-
  lib/FFPoly.lean — T46 shared library, cycle 64: sum of polynomial values over a finite field = −(coefficient of x^(q−1)).

  Finite field data from LibFFSum (els, |els| = q = n + 2, Fermat, q·1 = 0, 1 ≠ 0, integral domain) and a coefficient list f (LibPoly.ev):
    coeff f j            j-th coefficient (0 if absent)
    ev_sum               ev f x = Σ_{j<|f|} f_j x^j
    sum_ev               Σ_x f(x) = Σ_{j<|f|} f_j · Σ_x x^j
    sum_low              |f| ≤ q − 1 (degree ≤ q − 2) ⇒ Σ_x f(x) = 0
    coeff_top            |f| = q (degree ≤ q − 1) ⇒ Σ_x f(x) = −f_(q−1)
  (LANGLANDS_LOG: "a general 'coefficient of x^(q−1)' lemma for any polynomial".) Basis for Chevalley–Warning type results.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FFSum

namespace LibFFPoly
open DetChain LibRing LibSum LibSemi LibPoly LibLegSum LibDist LibFFSum

variable {R : Type} [DecidableEq R] (K : CRing R)

def coeff : List R → Nat → R
  | [], _ => K.zero
  | c :: _, 0 => c
  | _ :: f, j + 1 => coeff f j

omit [DecidableEq R] in
theorem ev_sum (x : R) : ∀ f : List R, ev K f x = sum (toSemi K) (fun j => K.mul (coeff K f j) (pw K x j)) (rng f.length)
  | [] => rfl
  | c :: f => by
    show K.add c (K.mul x (ev K f x)) = sum (toSemi K) (fun j => K.mul (coeff K (c :: f) j) (pw K x j)) (rng (f.length + 1))
    rw [show f.length + 1 = 1 + f.length by lib_nat, sum_rng_add, LibBinom.sum_rng_one, ev_sum x f]
    have e : ∀ j, K.mul (coeff K (c :: f) (1 + j)) (pw K x (1 + j)) = K.mul x (K.mul (coeff K f j) (pw K x j)) := by
      intro j
      rw [show 1 + j = j + 1 by lib_nat]
      show K.mul (coeff K f j) (K.mul (pw K x j) x) = _
      lib_ring
    rw [sum_ext (toSemi K) _ _ e,
      show sum (toSemi K) (fun j => K.mul x (K.mul (coeff K f j) (pw K x j))) (rng f.length)
        = K.mul x (sum (toSemi K) (fun j => K.mul (coeff K f j) (pw K x j)) (rng f.length)) from (mul_sum (toSemi K) _ _ _).symm]
    show K.add c (K.mul x _) = K.add (K.mul c K.one) (K.mul x _)
    lib_ring

omit [DecidableEq R] in
theorem sum_ev (els f : List R) :
    sum (toSemi K) (fun x => ev K f x) els
      = sum (toSemi K) (fun j => K.mul (coeff K f j) (sum (toSemi K) (fun x => pw K x j) els)) (rng f.length) := by
  rw [sum_ext (toSemi K) _ _ (fun x => ev_sum K x f), sum_swap (toSemi K)]
  apply sum_ext (toSemi K); intro j
  exact (mul_sum (toSemi K) _ _ _).symm

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hK h10 hd hall hlen hfer hq in
/-- 0 ≤ j < q − 1 ⇒ Σ_x x^j = 0. -/
theorem powsum_low (j : Nat) (hj : j < n + 1) : sum (toSemi K) (fun x => pw K x j) els = K.zero := by
  cases j with
  | zero => exact powsum_zero_k K els n hlen hq
  | succ j' =>
    have hr : 0 < LibMod.md (n + 1) (j' + 1) := by
      rw [LibMod.md_of_lt (Nat.succ_le_succ (Nat.zero_le n)) hj]; exact Nat.succ_le_succ (Nat.zero_le j')
    obtain ⟨g, hg0, hg⟩ := exists_nontriv K hK els hd hall n hlen hfer h10 (j' + 1) hr
    exact powsum_nontriv K hK els hd hall n hfer (j' + 1) g hg0 hg

include hK h10 hd hall hlen hfer hq in
/-- **Degree ≤ q − 2 ⇒ Σ_x f(x) = 0.** -/
theorem sum_low (f : List R) (hf : f.length ≤ n + 1) : sum (toSemi K) (fun x => ev K f x) els = K.zero := by
  rw [sum_ev, sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun j hj => by
    rw [powsum_low K hK h10 els hd hall n hlen hfer hq j (Nat.lt_of_lt_of_le (LibBinom.mem_rng hj) hf)]; lib_ring)]
  exact sum_zero (toSemi K) _

include hK h10 hd hall hlen hfer hq in
/-- **Coefficient of x^(q−1).** |f| = q ⇒ Σ_x f(x) = −f_(q−1). -/
theorem coeff_top (f : List R) (hf : f.length = n + 2) :
    sum (toSemi K) (fun x => ev K f x) els = K.neg (coeff K f (n + 1)) := by
  rw [sum_ev, hf, show n + 2 = n + 1 + 1 from rfl, sum_rng_succ]
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun j hj => by
    rw [powsum_low K hK h10 els hd hall n hlen hfer hq j (LibBinom.mem_rng hj)]; lib_ring),
    show sum (toSemi K) (fun _ => K.zero) (rng (n + 1)) = K.zero from sum_zero (toSemi K) _]
  have := powsum_div K els hd hall n hlen hfer hq 0
  rw [show (n + 1) * (0 + 1) = n + 1 by lib_nat] at this
  rw [this]
  show K.add K.zero (K.mul (coeff K f (n + 1)) (K.neg K.one)) = _
  lib_ring

end LibFFPoly

#print axioms LibFFPoly.ev_sum
#print axioms LibFFPoly.sum_ev
#print axioms LibFFPoly.sum_low
#print axioms LibFFPoly.coeff_top

#print axioms LibFFPoly.powsum_low
