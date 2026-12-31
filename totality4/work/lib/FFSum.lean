/-
  lib/FFSum.lean — T46 shared library, cycle 63: power sums over a general finite field.

  LANGLANDS_LOG: "a general 'coefficient of x^(q−1)' lemma for any polynomial — needs polynomial lists over FF".
  A finite field is given as "a duplicate-free list of all elements": K an integral domain, [DecidableEq R], els duplicate-free and containing every element, |els| = q = n + 2,
  Fermat (x ≠ 0 ⇒ x^(n+1) = 1), q·1 = 0. (𝔽_p is supplied by allZN, 𝔽_{p²} by LibFp2.allQ.)
    onehotK            each element occurs once in els (sum of indicator values in K = 1)
    sum_unit           c ≠ 0 ⇒ Σ_x f(c x) = Σ_x f(x)
    powsum_zero_k      Σ_x x^0 = 0                   (q·1 = 0)
    powsum_nontriv     g ≠ 0, g^k ≠ 1 ⇒ Σ_x x^k = 0
    exists_nontriv     0 < k mod (q−1) ⇒ ∃ g ≠ 0, g^k ≠ 1     (x^r − 1 has at most r roots)
    powsum_div         k = (q−1) t, t ≥ 1 ⇒ Σ_x x^k = −1
  (Next cycle: for polynomials, Σ_x f(x) = −[x^(q−1)] f.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Distinct
import lib.CubicCrit

namespace LibFFSum
open DetChain LibRing LibSum LibSemi LibPoly LibLegSum LibDist

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- The indicator sum of an element in a duplicate-free list is 1 (in K). -/
theorem onehot_dist_K (z : R) : ∀ l : List R, Dist l → z ∈ l → OneHotK (toSemi K) l z
  | [], _, h => nomatch h
  | a :: l, ⟨h1, h2⟩, hz => by
    unfold OneHotK
    show K.add (indK (toSemi K) (decide (a = z))) (sum (toSemi K) (fun x => indK (toSemi K) (decide (x = z))) l) = K.one
    by_cases e : a = z
    · rw [decide_eq_true e]
      have : sum (toSemi K) (fun x => indK (toSemi K) (decide (x = z))) l = K.zero := by
        rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) l (fun x hx => by
          rw [decide_eq_false (fun h => h1 x hx (h.trans e.symm))]; rfl)]
        exact sum_zero (toSemi K) l
      rw [this]; show K.add K.one K.zero = K.one; exact add_zero' K _
    · rw [decide_eq_false e]
      cases hz with
      | head => exact absurd rfl e
      | tail _ hz' =>
        have := onehot_dist_K z l h2 hz'
        unfold OneHotK at this
        rw [this]; show K.add K.zero K.one = K.one; exact K.zero_add _

variable (hK : NoZD K) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hd hall hfer in
/-- c ≠ 0 ⇒ Σ_x f(c x) = Σ_x f(x). -/
theorem sum_unit (c : R) (hc : c ≠ K.zero) (f : R → R) :
    sum (toSemi K) (fun x => f (K.mul c x)) els = sum (toSemi K) f els := by
  -- inverse c^n
  have hinv : K.mul c (pw K c n) = K.one := by
    rw [K.mul_comm]; exact hfer c hc
  exact reindex_bij (toSemi K) els (fun z => onehot_dist_K K z els hd (hall z)) (K.mul c) (K.mul (pw K c n))
    (fun x => by rw [← K.mul_assoc, hinv, K.one_mul])
    (fun x => by rw [← K.mul_assoc, K.mul_comm (pw K c n) c, hinv, K.one_mul]) f

omit [DecidableEq R] in
include hlen hq in
/-- Σ_x x^0 = q·1 = 0. -/
theorem powsum_zero_k : sum (toSemi K) (fun x => pw K x 0) els = K.zero := by
  have : ∀ l : List R, sum (toSemi K) (fun x => pw K x 0) l = castN K l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => show K.add K.one _ = K.add K.one _; rw [ih]
  rw [this, hlen, hq]

include hK hd hall hfer in
/-- g ≠ 0, g^k ≠ 1 ⇒ Σ_x x^k = 0. -/
theorem powsum_nontriv (k : Nat) (g : R) (hg0 : g ≠ K.zero) (hg : pw K g k ≠ K.one) :
    sum (toSemi K) (fun x => pw K x k) els = K.zero := by
  let S := sum (toSemi K) (fun x => pw K x k) els
  have e : S = K.mul (pw K g k) S := by
    calc S = sum (toSemi K) (fun x => pw K (K.mul g x) k) els := (sum_unit K els hd hall n hfer g hg0 (fun x => pw K x k)).symm
      _ = sum (toSemi K) (fun x => K.mul (pw K g k) (pw K x k)) els := sum_ext (toSemi K) _ _ (fun x => LibEuler.mul_pw_r K g x k) _
      _ = K.mul (pw K g k) S := (mul_sum (toSemi K) _ _ _).symm
  have z : K.mul (sub K (pw K g k) K.one) S = K.zero := by
    have : K.mul (sub K (pw K g k) K.one) S = sub K (K.mul (pw K g k) S) S := by lib_ring
    rw [this, ← e]; lib_ring
  cases hK _ _ z with
  | inl h => exact absurd (LibVieta.sub_zero_eq K _ _ h) hg
  | inr h => exact h

omit [DecidableEq R] in
include hK in
/-- Root bound in a general integral domain: if a duplicate-free l consists of roots of x^(d+1) = c (c ≠ 0), then |l| ≤ d + 1. -/
theorem roots_le (d : Nat) (c : R) (hc : c ≠ K.zero) (l : List R) (hdl : Dist l)
    (hr : ∀ x, x ∈ l → pw K x (d + 1) = c) : l.length ≤ d + 1 := by
  let P : List R := addP K [K.neg c] (LibEulerCrit.monoP K (d + 1))
  have evP : ∀ x, ev K P x = sub K (pw K x (d + 1)) c := by
    intro x
    show ev K (addP K [K.neg c] (LibEulerCrit.monoP K (d + 1))) x = _
    rw [ev_addP, LibEulerCrit.ev_monoP]
    show K.add (K.add (K.neg c) (K.mul x K.zero)) (pw K x (d + 1)) = _
    lib_ring
  have lenP : P.length = d + 1 + 1 := by
    show (LibEulerCrit.monoP K d).length + 1 = d + 1 + 1; rw [LibEulerCrit.len_monoP]
  have notZ : ¬ AllZ K P := by
    intro hz
    have h0 : K.add (K.neg c) K.zero = K.zero := hz.1
    apply hc
    have e1 : c = K.neg (K.add (K.neg c) K.zero) := by lib_ring
    rw [e1, h0]; lib_ring
  have := roots_lt K hK P l notZ hdl (fun x hx => by rw [evP, hr x hx]; lib_ring)
  rw [lenP] at this
  exact Nat.le_of_lt_succ this

/-- List of units. -/
def units : List R := filt (fun x => !decide (x = K.zero)) els

include hd hall hlen in
theorem len_units : (units K els).length = n + 1 := by
  have := len_filt_ne K.zero els (LibCubicCrit.dist_cnt K.zero els hd (hall _))
  unfold units
  rw [hlen] at this
  exact Nat.succ.inj this

include hK hd hall hlen hfer in
/-- **Nontrivial element.** k mod (q−1) > 0 ⇒ ∃ g ≠ 0, g^k ≠ 1. -/
theorem exists_nontriv (h10 : K.one ≠ K.zero) (k : Nat) (hr : 0 < LibMod.md (n + 1) k) :
    ∃ g, g ≠ K.zero ∧ pw K g k ≠ K.one := by
  have hpos : 0 < n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have reduce : ∀ x, x ≠ K.zero → pw K x k = pw K x (LibMod.md (n + 1) k) := by
    intro x hx
    conv => lhs; rw [LibMod.spec (n + 1) k]
    rw [LibEuler.pw_add_r, LibEuler.pw_mul_r, hfer x hx, LibFermat.pw_one]; lib_ring
  cases LibNonRes.some_or_all (fun x => pw K x k = K.one) (units K els) with
  | inr h =>
    obtain ⟨x, hx, hn⟩ := h
    have hx0 : x ≠ K.zero := by
      have := (mem_filt hx).2
      intro e; rw [e, decide_eq_true rfl] at this; exact Bool.noConfusion this
    exact ⟨x, hx0, hn⟩
  | inl hall' =>
    exfalso
    obtain ⟨r', hr'⟩ : ∃ r', LibMod.md (n + 1) k = r' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
    have hle := roots_le K hK r' K.one h10 (units K els) (dist_filt _ hd) (fun x hx => by
      have hx0 : x ≠ K.zero := by
        have := (mem_filt hx).2
        intro e; rw [e, decide_eq_true rfl] at this; exact Bool.noConfusion this
      rw [← hr', ← reduce x hx0]; exact hall' x hx)
    rw [len_units K els hd hall n hlen, ← hr'] at hle
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle (LibMod.md_lt hpos k))

include hd hall hlen hfer hq in
/-- **k = (q−1)t, t ≥ 1 ⇒ Σ_x x^k = −1.** -/
theorem powsum_div (t : Nat) :
    sum (toSemi K) (fun x => pw K x ((n + 1) * (t + 1))) els = K.neg K.one := by
  have pt : ∀ x, pw K x ((n + 1) * (t + 1)) = sub K K.one (indK (toSemi K) (decide (x = K.zero))) := by
    intro x
    by_cases hx : x = K.zero
    · rw [decide_eq_true hx, hx, show (n + 1) * (t + 1) = ((n + 1) * t + n) + 1 by lib_nat]
      show K.mul (pw K K.zero ((n + 1) * t + n)) K.zero = sub K K.one K.one; lib_ring
    · rw [decide_eq_false hx, LibEuler.pw_mul_r, hfer x hx, LibFermat.pw_one]
      show K.one = sub K K.one K.zero; lib_ring
  rw [sum_ext (toSemi K) _ _ pt, sum_sub K (fun _ => K.one) (fun x => indK (toSemi K) (decide (x = K.zero))) els]
  have h1 : sum (toSemi K) (fun _ => K.one) els = castN K (n + 2) := by
    have : ∀ l : List R, sum (toSemi K) (fun _ => K.one) l = castN K l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => show K.add K.one _ = K.add K.one _; rw [ih]
    rw [this, hlen]
  have h2 := onehot_dist_K K K.zero els hd (hall _)
  unfold OneHotK at h2
  rw [h1, hq, h2]
  show sub K K.zero K.one = K.neg K.one
  lib_ring

end LibFFSum

#print axioms LibFFSum.sum_unit
#print axioms LibFFSum.powsum_zero_k
#print axioms LibFFSum.powsum_nontriv
#print axioms LibFFSum.roots_le
#print axioms LibFFSum.exists_nontriv
#print axioms LibFFSum.powsum_div


#print axioms LibFFSum.onehot_dist_K
#print axioms LibFFSum.len_units
