/-
  ym/TPoly — T45, G35b-2 (step D2i): for A_s = (p₁, q₁; s + β, q₂) the representation-matrix entries and the trace
  T_n(A_s) are polynomials of degree ≤ n in s, and so is the Chebyshev sum S_n(t, e(s)) for e(s) linear in s.
  Lean 4 core only, no axioms.
-/
import ym.IsPoly
import ym.DiagT

namespace TPoly

open DetChain LibRing LibSum Homog HomogId IsPoly MatTrace ChebSum

variable {R : Type} (K : CRing R)

def ps (β s : R) : R := K.add (K.mul K.one s) β

theorem iter_poly (c0 : Nat → R) (β q : R) : ∀ d m, IsPoly K d (fun s => iterLin K c0 (ps K β s) q d m)
  | 0, m => poly_const K (c0 m)
  | d + 1, 0 => by
    have h := poly_raise K (poly_smul K q (iter_poly c0 β q d 0))
    exact h
  | d + 1, m + 1 => by
    have h := poly_add K (poly_lin K K.one β (iter_poly c0 β q d m)) (poly_raise K (poly_smul K q (iter_poly c0 β q d (m + 1))))
    exact h

theorem poly_to (n k : Nat) {φ : R → R} (h : IsPoly K (n - k) φ) : IsPoly K n φ := by
  cases Nat.lt_or_ge k (n + 1) with
  | inl hk =>
    have := poly_le K h k
    rw [show n - k + k = k + (n - k) by lib_nat, add_sub_le hk] at this; exact this
  | inr hk =>
    have e : n - k = 0 := by
      obtain ⟨j, ej⟩ : ∃ j, k = n + 1 + j := by
        cases Nat.lt_or_ge n k with
        | inl h => obtain ⟨j, ej⟩ := MatId.lt_split h; exact ⟨j, ej⟩
        | inr h => exact absurd hk (Nat.not_le_of_lt (Nat.lt_succ_of_le h))
      rw [ej]
      clear ej h hk
      induction n with
      | zero => show 0 - (0 + 1 + j) = 0; rw [show 0 + 1 + j = j + 1 by lib_nat]; exact Nat.zero_sub _
      | succ n ih => rw [show n + 1 + 1 + j = (n + 1 + j) + 1 by lib_nat, ss]; exact ih
    rw [e] at h
    have := poly_le K h n
    rw [show 0 + n = n by lib_nat] at this; exact this

def As (p1 q1 β q2 s : R) : M2 R := ⟨p1, q1, ps K β s, q2⟩

theorem T_poly (p1 q1 β q2 : R) (n : Nat) : IsPoly K n (fun s => T K (As K p1 q1 β q2 s) n) :=
  poly_sum K n (fun k s => Mat K (As K p1 q1 β q2 s) n k k)
    (fun k => poly_to K n k (iter_poly K (linC K k p1 q1) β q2 (n - k) k)) (rng (n + 1))

theorem poly_congr {N : Nat} {φ ψ : R → R} (h : IsPoly K N φ) (e : ∀ s, ψ s = φ s) : IsPoly K N ψ := by
  obtain ⟨c, hc, ec⟩ := h
  exact ⟨c, hc, fun s => (e s).trans (ec s)⟩

/-- S_n(t, e(s)) with e(s) = α s + γ is a polynomial of degree ≤ n -/
theorem S_poly (t α γ : R) : ∀ n, IsPoly K n (fun s => S K t (K.add (K.mul α s) γ) n)
  | 0 => poly_congr K (poly_const K K.one) (fun s => S_zero K _ _)
  | 1 => poly_congr K (poly_raise K (poly_const K t)) (fun s => S_one K _ _)
  | n + 2 => poly_congr K (poly_add K (poly_raise K (poly_smul K t (S_poly t α γ (n + 1))))
      (poly_raise K (poly_lin K α γ (S_poly t α γ n)))) (fun s => S_rec K _ _ n)

end TPoly

#print axioms TPoly.iter_poly
#print axioms TPoly.T_poly
#print axioms TPoly.S_poly
