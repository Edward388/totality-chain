/-
  lib/PtFrobInj.lean — T46 shared library: the Frobenius is injective on a ring without zero divisors of
  characteristic p, and on its polynomial ring.
    pw_eq_zero    NoZD K, a^(n+1) = 0 ⇒ a = 0
    frob_sub      (a − b)^p = a^p − b^p
    frob_inj      NoZD K, a^p = b^p ⇒ a = b
    frobT_inj     NoZD K, f^p = g^p in R[x] ⇒ f = g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFrobIter

namespace LibPtFrobInj
open DetChain LibRing LibPoly LibPolyNorm LibPolyCRing LibPtFrob LibPtFrobRoot

variable {R : Type} (K : CRing R)

theorem pw_eq_zero (hK : NoZD K) (a : R) : ∀ n : Nat, pw K a (n + 1) = K.zero → a = K.zero
  | 0, h => by rw [← pw_one K a]; exact h
  | n + 1, h => match hK _ _ h with
    | Or.inl h' => pw_eq_zero hK a n h'
    | Or.inr h' => h'

variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem frob_sub (a b : R) : pw K (sub K a b) (k + 1) = sub K (pw K a (k + 1)) (pw K b (k + 1)) := by
  show pw K (K.add a (K.neg b)) (k + 1) = K.add _ (K.neg _)
  rw [LibFrob.frob_add K k hp hc, frob_neg K k hp hc]

include hp hc in
/-- **The Frobenius is injective** on a ring of characteristic p without zero divisors. -/
theorem frob_inj (hK : NoZD K) (a b : R) (h : pw K a (k + 1) = pw K b (k + 1)) : a = b := by
  have h0 : sub K a b = K.zero := pw_eq_zero K hK _ k (by
    rw [frob_sub K k hp hc, h]; show K.add (pw K b (k + 1)) (K.neg (pw K b (k + 1))) = K.zero
    generalize pw K b (k + 1) = u; lib_ring)
  have e : a = K.add (sub K a b) b := by show a = K.add (K.add a (K.neg b)) b; lib_ring
  rw [e, h0]; lib_ring

include hp hc in
/-- **f^p = g^p ⇒ f = g** in R[x], R without zero divisors of characteristic p. -/
theorem frobT_inj [DecidableEq R] (hK : NoZD K) (f g : Pt K) (h : pw (polyR K) f (k + 1) = pw (polyR K) g (k + 1)) :
    f = g :=
  frob_inj (polyR K) k hp (char_polyR K k hc) (LibPtDomain.pt_nozd K hK) f g h

end LibPtFrobInj

#print axioms LibPtFrobInj.pw_eq_zero
#print axioms LibPtFrobInj.frob_sub
#print axioms LibPtFrobInj.frob_inj
#print axioms LibPtFrobInj.frobT_inj
