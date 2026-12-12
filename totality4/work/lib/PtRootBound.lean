/-
  lib/PtRootBound.lean — T46 shared library: a nonzero polynomial over a ring without zero divisors has at
  most deg f distinct roots (lengths of normal forms are deg + 1):
    len_of_top           a normal form whose coefficient n is nonzero and vanishes above n has length n+1
    len_linT             1 ≠ 0  ⇒  x − a has length 2
    len_prodLin          NoZD, 1 ≠ 0  ⇒  Π_{a ∈ l} (x − a) has length |l| + 1
    len_pos              g ≠ 0  ⇒  g has length m + 1 for some m
    root_bound           NoZD, 1 ≠ 0, f ≠ 0, l distinct roots of f  ⇒  |l| + 1 ≤ length f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtDeg

namespace LibPtRootBound
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyEv LibPtFactor LibPtRoots LibPtDeg

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem len_of_top (l : List R) (hl : trim K l = l) (n : Nat) (h1 : cf K l n ≠ K.zero)
    (h2 : ∀ j, n < j → cf K l j = K.zero) : l.length = n + 1 := by
  cases Nat.lt_or_ge l.length (n + 1) with
  | inl hlt => exact absurd (cf_ge K l n (Nat.le_of_lt_succ hlt)) h1
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl he => exact he.symm
    | inr hgt =>
      cases hL : l.length with
      | zero => rw [hL] at hgt; exact absurd hgt (Nat.not_lt_zero _)
      | succ k =>
        rw [hL] at hgt
        exact absurd (h2 k (Nat.lt_of_succ_lt_succ hgt)) (top_of_trim K l k hl hL)

theorem cf_linT (a : R) (j : Nat) :
    cf K (linT K a).1 j = K.add (cf K [K.zero, K.one] j) (K.mul (K.neg K.one) (cf K [a] j)) := by
  show cf K (emb K (addP K (emb K [K.zero, K.one]).1 (emb K (mulC K (K.neg K.one) (emb K [a]).1)).1)).1 j = _
  rw [val_emb, cf_addP, val_emb, val_emb, cf_mulC, val_emb]

theorem len_linT (h10 : K.one ≠ K.zero) (a : R) : (linT K a).1.length = 1 + 1 := by
  refine len_of_top K _ (linT K a).2 1 ?_ ?_
  · rw [cf_linT]; show K.add K.one (K.mul (K.neg K.one) K.zero) ≠ K.zero
    intro h; exact h10 (Eq.trans (by lib_ring) h)
  · intro j hj
    cases j with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ j =>
      cases j with
      | zero => exact absurd hj (Nat.lt_irrefl _)
      | succ j => rw [cf_linT]; show K.add K.zero (K.mul (K.neg K.one) K.zero) = K.zero; lib_ring

theorem len_prodLin (hK : NoZD K) (h10 : K.one ≠ K.zero) : ∀ l : List R, (prodLin K l).1.length = l.length + 1
  | [] => by
    refine len_of_top K _ (prodLin K []).2 0 ?_ ?_
    · show cf K (emb K [K.one]).1 0 ≠ K.zero
      rw [val_emb]; exact h10
    · intro j hj
      show cf K (emb K [K.one]).1 j = K.zero
      rw [val_emb]
      cases j with
      | zero => exact absurd hj (Nat.lt_irrefl _)
      | succ j => rfl
  | a :: l => len_mul K hK (linT K a) (prodLin K l) 1 l.length (len_linT K h10 a) (len_prodLin hK h10 l)

theorem len_pos (g : Pt K) (hg : g ≠ (polyR K).zero) : ∃ m : Nat, g.1.length = m + 1 := by
  cases hL : g.1 with
  | nil => exact absurd (Subtype.ext hL) hg
  | cons c t => exact ⟨t.length, rfl⟩

/-- **At most deg f distinct roots.** -/
theorem root_bound (hK : NoZD K) (h10 : K.one ≠ K.zero) (f : Pt K) (hf : f ≠ (polyR K).zero)
    (l : List R) (hd : Dist l) (hr : ∀ a, a ∈ l → evP K a f = K.zero) : l.length + 1 ≤ f.1.length := by
  cases roots_prod K hK l hd f hr with
  | intro g hg =>
    have hg0 : g ≠ (polyR K).zero := fun h0 => hf (by rw [hg, h0]; lib_ring)
    cases len_pos K g hg0 with
    | intro m hm =>
      rw [hg, len_mul K hK (prodLin K l) g l.length m (len_prodLin K hK h10 l) hm]
      exact Nat.succ_le_succ (Nat.le_add_left _ _)

end LibPtRootBound

#print axioms LibPtRootBound.len_of_top
#print axioms LibPtRootBound.cf_linT
#print axioms LibPtRootBound.len_linT
#print axioms LibPtRootBound.len_prodLin
#print axioms LibPtRootBound.len_pos
#print axioms LibPtRootBound.root_bound
