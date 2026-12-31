/-
  lib/acc/AccCWDeg.lean — T46 shared library (P vs NP cell 5' round 1690, route (u1) step 2). A polynomial in k
  variables over a commutative ring is a list of terms (c, es) with exponent lists es of length k; evalP P xs =
  Σ c · Π x_i^(e_i). The box sum over els^k is linear (lsum_add, lsum_zero, lsum_sumL). A monomial of total degree
  < k (q − 1) has an exponent below q − 1 (low_of_deg), so over a finite field with q elements the box sum of a
  polynomial all of whose terms have total degree < k (q − 1) vanishes (poly_sum_zero) — Chevalley–Warning's sum
  identity for any q.
    esum, evalP, lsum_add, lsum_zero, lsum_sumL, lsum_evalP, low_of_deg, poly_sum_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCWMulti

namespace LibAccCWDeg
open DetChain LibRing LibSum LibSemi LibPoly LibAccCWMulti

/-- total degree of an exponent list. -/
def esum : List Nat → Nat
  | [] => 0
  | e :: es => e + esum es

theorem high_sum (n : Nat) : ∀ es : List Nat, es.any (fun e => Nat.blt e (n + 1)) = false →
    es.length * (n + 1) ≤ esum es
  | [], _ => by show 0 * (n + 1) ≤ 0; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | e :: es, h => by
    have e1 : (e :: es).any (fun e => Nat.blt e (n + 1)) = (Nat.blt e (n + 1) || es.any (fun e => Nat.blt e (n + 1))) := rfl
    rw [e1] at h
    cases hb : Nat.blt e (n + 1) with
    | true => rw [hb] at h; exact Bool.noConfusion h
    | false =>
      rw [hb] at h
      have h1 : n + 1 ≤ e := by
        cases Nat.lt_or_ge e (n + 1) with
        | inl hl =>
          have ht : Nat.ble (e + 1) (n + 1) = true := Nat.ble_eq_true_of_le hl
          have hb' : Nat.ble (e + 1) (n + 1) = false := hb
          rw [ht] at hb'; exact Bool.noConfusion hb'
        | inr hg => exact hg
      have h2 := high_sum n es h
      show (es.length + 1) * (n + 1) ≤ e + esum es
      rw [Nat.succ_mul]
      rw [Nat.add_comm (es.length * (n + 1)) (n + 1)]
      exact Nat.add_le_add h1 h2

/-- **a monomial of total degree < k (q − 1) has an exponent below q − 1.** -/
theorem low_of_deg (n : Nat) (es : List Nat) (h : esum es < es.length * (n + 1)) :
    es.any (fun e => Nat.blt e (n + 1)) = true := by
  cases hb : es.any (fun e => Nat.blt e (n + 1)) with
  | true => rfl
  | false => exact absurd (high_sum n es hb) (Nat.not_le_of_gt h)

variable {R : Type} [DecidableEq R] (K : CRing R) (els : List R)

/-- Σ_{(c, es) ∈ P} c · Π x_i^(e_i). -/
def evalP (P : List (R × List Nat)) (xs : List R) : R :=
  sum (toSemi K) (fun t => K.mul t.1 (mono K t.2 xs)) P

omit [DecidableEq R] in
theorem lsum_add : ∀ (k : Nat) (f g : List R → R),
    lsum K els k (fun xs => K.add (f xs) (g xs)) = K.add (lsum K els k f) (lsum K els k g)
  | 0, _, _ => rfl
  | k + 1, f, g => by
    show sum (toSemi K) (fun a => lsum K els k (fun xs => K.add (f (a :: xs)) (g (a :: xs)))) els =
      K.add (sum (toSemi K) (fun a => lsum K els k (fun xs => f (a :: xs))) els)
        (sum (toSemi K) (fun a => lsum K els k (fun xs => g (a :: xs))) els)
    rw [sum_ext (toSemi K) _ _ (fun a => lsum_add k (fun xs => f (a :: xs)) (fun xs => g (a :: xs))) els]
    exact sum_add (toSemi K) _ _ els

omit [DecidableEq R] in
theorem lsum_zero : ∀ k : Nat, lsum K els k (fun _ => K.zero) = K.zero
  | 0 => rfl
  | k + 1 => by
    show sum (toSemi K) (fun a => lsum K els k (fun _ => K.zero)) els = K.zero
    rw [sum_ext (toSemi K) _ _ (fun a => lsum_zero k) els]
    exact sum_zero (toSemi K) els

omit [DecidableEq R] in
theorem lsum_sumL {T : Type} (k : Nat) (g : T → List R → R) : ∀ Ps : List T,
    lsum K els k (fun xs => sum (toSemi K) (fun t => g t xs) Ps) = sum (toSemi K) (fun t => lsum K els k (g t)) Ps
  | [] => lsum_zero K els k
  | t :: Ps => by
    show lsum K els k (fun xs => K.add (g t xs) (sum (toSemi K) (fun t => g t xs) Ps)) =
      K.add (lsum K els k (g t)) (sum (toSemi K) (fun t => lsum K els k (g t)) Ps)
    rw [lsum_add, lsum_sumL k g Ps]

omit [DecidableEq R] in
theorem lsum_evalP (k : Nat) (P : List (R × List Nat)) :
    lsum K els k (evalP K P) = sum (toSemi K) (fun t => K.mul t.1 (lsum K els k (mono K t.2))) P := by
  show lsum K els k (fun xs => sum (toSemi K) (fun t => K.mul t.1 (mono K t.2 xs)) P) = _
  rw [lsum_sumL K els k (fun t xs => K.mul t.1 (mono K t.2 xs)) P]
  exact sum_ext (toSemi K) _ _ (fun t => lsum_mulL K els t.1 k (mono K t.2)) P

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (hd : LibPoly.Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hK h10 hd hall hlen hfer hq in
/-- **Chevalley–Warning sum identity:** every term of length k and total degree < k (q − 1) ⇒ Σ_{x ∈ F^k} P(x) = 0. -/
theorem poly_sum_zero (k : Nat) (P : List (R × List Nat))
    (hP : ∀ t, t ∈ P → t.2.length = k ∧ esum t.2 < k * (n + 1)) :
    lsum K els k (evalP K P) = K.zero := by
  rw [lsum_evalP]
  have : ∀ t, t ∈ P → K.mul t.1 (lsum K els k (mono K t.2)) = K.zero := by
    intro t ht
    have ⟨hl, hdg⟩ := hP t ht
    have h0 := mono_sum_zero K els hK h10 hd hall n hlen hfer hq t.2 (low_of_deg n t.2 (by rw [hl]; exact hdg))
    rw [hl] at h0
    rw [h0]; lib_ring
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) P this]
  exact sum_zero (toSemi K) P

end LibAccCWDeg

#print axioms LibAccCWDeg.high_sum
#print axioms LibAccCWDeg.low_of_deg
#print axioms LibAccCWDeg.lsum_add
#print axioms LibAccCWDeg.lsum_zero
#print axioms LibAccCWDeg.lsum_sumL
#print axioms LibAccCWDeg.lsum_evalP
#print axioms LibAccCWDeg.poly_sum_zero
