/-
  lib/PtSmallLen.lean — T46 shared library: "degree < d" in the polynomial ring Pt K of lib/PolyCRing, as a
  coefficient condition and as a length bound:
    small_of_len         length r ≤ d  ⇒  Small d r
    len_of_small         Small d r  ⇒  length r ≤ d
    small_add, small_neg, small_Cmul, small_zero     closure of Small d
    len_add_le           length a ≤ d, length b ≤ d  ⇒  length (a + b) ≤ d
    len_sub_le           the same for a − b
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtDivUnique

namespace LibPtSmallLen
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtDeg LibPtDivMonic

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem small_of_len (d : Nat) (r : Pt K) (h : r.1.length ≤ d) : Small K d r :=
  fun j hj => cf_ge K r.1 j (Nat.le_trans h hj)

theorem len_of_small (d : Nat) (r : Pt K) (h : Small K d r) : r.1.length ≤ d := by
  cases Nat.lt_or_ge d r.1.length with
  | inr hge => exact hge
  | inl hlt =>
    cases hL : r.1.length with
    | zero => rw [hL] at hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ k =>
      rw [hL] at hlt
      exact absurd (h k (Nat.le_of_lt_succ hlt)) (top_of_trim K r.1 k r.2 hL)

theorem small_zero (d : Nat) : Small K d (polyR K).zero := fun _ _ => rfl

theorem small_add (d : Nat) (a b : Pt K) (ha : Small K d a) (hb : Small K d b) : Small K d ((polyR K).add a b) :=
  fun j hj => by rw [cf_addT, ha j hj, hb j hj]; lib_ring

theorem small_neg (d : Nat) (a : Pt K) (ha : Small K d a) : Small K d ((polyR K).neg a) :=
  fun j hj => by rw [cf_negT, ha j hj]; lib_ring

theorem small_Cmul (d : Nat) (c : R) (a : Pt K) (ha : Small K d a) : Small K d ((polyR K).mul (Cp K c) a) :=
  fun j hj => by rw [cf_CmulT, ha j hj]; lib_ring

theorem len_add_le (d : Nat) (a b : Pt K) (ha : a.1.length ≤ d) (hb : b.1.length ≤ d) :
    ((polyR K).add a b).1.length ≤ d :=
  len_of_small K d _ (small_add K d a b (small_of_len K d a ha) (small_of_len K d b hb))

theorem len_sub_le (d : Nat) (a b : Pt K) (ha : a.1.length ≤ d) (hb : b.1.length ≤ d) :
    ((polyR K).add a ((polyR K).neg b)).1.length ≤ d :=
  len_of_small K d _ (small_add K d a _ (small_of_len K d a ha) (small_neg K d b (small_of_len K d b hb)))

end LibPtSmallLen

#print axioms LibPtSmallLen.small_of_len
#print axioms LibPtSmallLen.len_of_small
#print axioms LibPtSmallLen.small_zero
#print axioms LibPtSmallLen.small_add
#print axioms LibPtSmallLen.small_neg
#print axioms LibPtSmallLen.small_Cmul
#print axioms LibPtSmallLen.len_add_le
#print axioms LibPtSmallLen.len_sub_le
