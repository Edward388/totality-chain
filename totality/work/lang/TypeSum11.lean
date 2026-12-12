/-
  lang/TypeSum11 — T51 / G4 (b2), (E1b uniform) step (L5), the sum over c: **if every c with w(c) ≠ 0 has counts of
  type f (for all N) or of type g (for all N), then the weighted sum is k f + (Σ w − k) g with one k for all N**:
    Σ_{c ∈ L} w(c) cnt(c, N) = k f(N) + (Σ_{c ∈ L} w(c) − k) g(N)    for every N.
  By induction on the list L (no choice: k is built from the case split at each c).  With f = r₁, g = r_A and
  w = [N c = −1] this gives the Brandt row r₁(pn) + p r₁(n/p) = k r₁(n) + (p + 1 − k) r_A(n).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import YMChain
import lang.BijCount
import lib.IntRing

namespace TypeSum11

open YMChain (sumK)
open BijCount (ZZ)

theorem step0 (wc cn k F G S : Int) (h0 : wc = 0) :
    wc * cn + (k * F + (S - k) * G) = k * F + ((wc + S) - k) * G := by
  rw [h0]; lib_int

theorem step1 (wc k F G S : Int) :
    wc * F + (k * F + (S - k) * G) = (wc + k) * F + ((wc + S) - (wc + k)) * G := by
  lib_int

theorem step2 (wc k F G S : Int) :
    wc * G + (k * F + (S - k) * G) = k * F + ((wc + S) - k) * G := by
  lib_int

/-- **one k for all N.** -/
theorem type_sum {C : Type} (w : C → Int) (cnt : C → Nat → Int) (f g : Nat → Int)
    (h : ∀ c, w c = 0 ∨ (∀ N, cnt c N = f N) ∨ (∀ N, cnt c N = g N)) :
    ∀ L : List C, ∃ k : Int, ∀ N : Nat,
      sumK ZZ (fun c => ZZ.mul (w c) (cnt c N)) L = k * f N + (sumK ZZ w L - k) * g N
  | [] => ⟨0, fun N => by show (0 : Int) = 0 * f N + (0 - 0) * g N; lib_int⟩
  | c :: L => by
    obtain ⟨k, hk⟩ := type_sum w cnt f g h L
    rcases h c with h0 | h1 | h2
    · refine ⟨k, fun N => ?_⟩
      show w c * cnt c N + sumK ZZ (fun c => ZZ.mul (w c) (cnt c N)) L = k * f N + ((w c + sumK ZZ w L) - k) * g N
      rw [hk N]
      exact step0 _ _ _ _ _ _ h0
    · refine ⟨w c + k, fun N => ?_⟩
      show w c * cnt c N + sumK ZZ (fun c => ZZ.mul (w c) (cnt c N)) L
        = (w c + k) * f N + ((w c + sumK ZZ w L) - (w c + k)) * g N
      rw [hk N, h1 N]
      exact step1 _ _ _ _ _
    · refine ⟨k, fun N => ?_⟩
      show w c * cnt c N + sumK ZZ (fun c => ZZ.mul (w c) (cnt c N)) L = k * f N + ((w c + sumK ZZ w L) - k) * g N
      rw [hk N, h2 N]
      exact step2 _ _ _ _ _

end TypeSum11

#print axioms TypeSum11.step0
#print axioms TypeSum11.step1
#print axioms TypeSum11.step2
#print axioms TypeSum11.type_sum
