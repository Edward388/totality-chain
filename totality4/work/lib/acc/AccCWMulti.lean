/-
  lib/acc/AccCWMulti.lean — T46 shared library (P vs NP cell 5' round 1689, route (u1) step 1: Chevalley–Warning over a
  general finite field). Points of F^k are lists of length k; lsum k g = Σ_{xs ∈ els^k} g xs (head coordinate
  outermost). A monomial with exponent list es is mono es xs = Π x_i^(e_i). The sum over the box splits off the
  head coordinate (lsum_mono_cons: Σ = (Σ_a a^e) · Σ_rest), and by LibFFCount.powsum_value Σ_a a^e = 0 when
  e < q − 1. Hence the box sum of a monomial vanishes as soon as one exponent is below q − 1 (mono_sum_zero), the
  core of the Chevalley–Warning theorem (a monomial of total degree < k (q − 1) has such an exponent).
    lsum, mono, lsum_ext, lsum_mulL, lsum_mono_cons, powsum_low, mono_sum_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FFCount

namespace LibAccCWMulti
open DetChain LibRing LibSum LibSemi LibPoly LibFFCount

variable {R : Type} [DecidableEq R] (K : CRing R) (els : List R)

/-- Σ over els^k (lists of length k). -/
def lsum : Nat → (List R → R) → R
  | 0, g => g []
  | k + 1, g => sum (toSemi K) (fun a => lsum k (fun xs => g (a :: xs))) els

/-- Π_i x_i^(e_i). -/
def mono : List Nat → List R → R
  | [], _ => K.one
  | _ :: _, [] => K.one
  | e :: es, a :: xs => K.mul (pw K a e) (mono es xs)

omit [DecidableEq R] in
theorem lsum_ext : ∀ (k : Nat) (g g' : List R → R), (∀ xs, g xs = g' xs) → lsum K els k g = lsum K els k g'
  | 0, _, _, h => h []
  | k + 1, g, g', h => by
    show sum (toSemi K) (fun a => lsum K els k (fun xs => g (a :: xs))) els =
      sum (toSemi K) (fun a => lsum K els k (fun xs => g' (a :: xs))) els
    exact sum_ext (toSemi K) _ _ (fun a => lsum_ext k _ _ (fun xs => h (a :: xs))) els

omit [DecidableEq R] in
theorem lsum_mulL (c : R) : ∀ (k : Nat) (g : List R → R),
    lsum K els k (fun xs => K.mul c (g xs)) = K.mul c (lsum K els k g)
  | 0, _ => rfl
  | k + 1, g => by
    show sum (toSemi K) (fun a => lsum K els k (fun xs => K.mul c (g (a :: xs)))) els =
      K.mul c (sum (toSemi K) (fun a => lsum K els k (fun xs => g (a :: xs))) els)
    rw [sum_ext (toSemi K) _ _ (fun a => lsum_mulL c k (fun xs => g (a :: xs))) els]
    exact (mul_sum (toSemi K) c _ els).symm

omit [DecidableEq R] in
theorem lsum_mono_cons (e : Nat) (es : List Nat) :
    lsum K els (es.length + 1) (mono K (e :: es)) =
      K.mul (sum (toSemi K) (fun a => pw K a e) els) (lsum K els es.length (mono K es)) := by
  show sum (toSemi K) (fun a => lsum K els es.length (fun xs => K.mul (pw K a e) (mono K es xs))) els = _
  rw [sum_ext (toSemi K) _ _ (fun a => lsum_mulL K els (pw K a e) es.length (mono K es)) els]
  exact (sum_mul (toSemi K) _ _ els).symm

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (hd : LibPoly.Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hK h10 hd hall hlen hfer hq in
/-- **the box sum of a monomial with an exponent below q − 1 vanishes.** -/
theorem mono_sum_zero : ∀ es : List Nat, es.any (fun e => Nat.blt e (n + 1)) = true →
    lsum K els es.length (mono K es) = K.zero
  | [], h => Bool.noConfusion h
  | e :: es, h => by
    show lsum K els (es.length + 1) (mono K (e :: es)) = K.zero
    rw [lsum_mono_cons]
    cases he : Nat.blt e (n + 1) with
    | true =>
      rw [LibFFPoly.powsum_low K hK h10 els hd hall n hlen hfer hq e (Nat.le_of_ble_eq_true he)]
      lib_ring
    | false =>
      have h' : es.any (fun e => Nat.blt e (n + 1)) = true := by
        have e1 : (e :: es).any (fun e => Nat.blt e (n + 1)) = (Nat.blt e (n + 1) || es.any (fun e => Nat.blt e (n + 1))) := rfl
        rw [e1, he] at h
        exact h
      rw [mono_sum_zero es h']
      lib_ring

end LibAccCWMulti

#print axioms LibAccCWMulti.lsum_ext
#print axioms LibAccCWMulti.lsum_mulL
#print axioms LibAccCWMulti.lsum_mono_cons
#print axioms LibAccCWMulti.mono_sum_zero
