/-
  lib/PtSplit.lean — T46 shared library: a monic polynomial of degree n with n distinct roots is the
  product of the linear factors, in the polynomial ring Pt K of lib/PolyCRing (no zero divisors, 1 ≠ 0):
    zero_of_eq_add       n = m + n  ⇒  m = 0        (by recursion, no axioms)
    split_monic          Monic n f, l distinct roots of f, |l| = n  ⇒  f = Π_{a ∈ l} (x − a)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtCRT

namespace LibPtSplit
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtRoots LibPtDeg
  LibPtRootBound LibPtUnits LibPtDivUnique LibPtMonicProd LibPtGcdMonic

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem zero_of_eq_add (m : Nat) : ∀ n : Nat, n = m + n → m = 0
  | 0, h => h.symm
  | n + 1, h => zero_of_eq_add m n (Nat.succ.inj h)

/-- **Monic with as many distinct roots as its degree ⇒ split.** -/
theorem split_monic (hK : NoZD K) (h10 : K.one ≠ K.zero) (n : Nat) (f : Pt K) (hf : Monic K n f)
    (l : List R) (hd : Dist l) (hl : l.length = n) (hr : ∀ a, a ∈ l → evP K a f = K.zero) :
    f = prodLin K l := by
  cases roots_prod K hK l hd f hr with
  | intro g hg =>
    have hg0 : g ≠ (polyR K).zero := fun h0 =>
      monic_ne_zero K h10 n f hf (by rw [hg, h0]; lib_ring)
    cases len_pos K g hg0 with
    | intro m hm =>
      have lf := len_monic K h10 f n hf.1 hf.2
      have lp := len_prodLin K hK h10 l
      have e := len_mul K hK (prodLin K l) g l.length m lp hm
      rw [← hg, lf, hl] at e
      have hm0 : m = 0 := zero_of_eq_add m n (Nat.succ.inj e)
      rw [hm0] at hm
      cases const_of_len_one K g hm with
      | intro c hc =>
        have hp := monic_prodLin K h10 l
        rw [hl] at hp
        have top := hf.1
        rw [hg, hc, cf_const_mul, hp.1] at top
        have hc1 : c = K.one := (by lib_ring : c = K.mul c K.one).trans top
        rw [hg, hc, hc1]; show (polyR K).mul (prodLin K l) (polyR K).one = prodLin K l; lib_ring

end LibPtSplit

#print axioms LibPtSplit.zero_of_eq_add
#print axioms LibPtSplit.split_monic
