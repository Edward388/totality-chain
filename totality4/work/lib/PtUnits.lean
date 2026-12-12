/-
  lib/PtUnits.lean — T46 shared library: over a commutative ring without zero divisors and with 1 ≠ 0, the
  units of the polynomial ring Pt K of lib/PolyCRing are the constant units:
    len_one              1 has length 1
    ne_zero_of_mul_one   f g = 1  ⇒  f ≠ 0
    const_of_len_one     length f = 1  ⇒  f = Cp c
    unit_const           f g = 1  ⇒  f = c, g = d with c d = 1
    const_unit           c d = 1  ⇒  Cp c · Cp d = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtRootBound

namespace LibPtUnits
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtDomain
  LibPtRoots LibPtDeg LibPtRootBound

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem len_one (hK : NoZD K) (h10 : K.one ≠ K.zero) : (polyR K).one.1.length = 0 + 1 :=
  len_prodLin K hK h10 []

theorem ne_zero_of_mul_one (h10 : K.one ≠ K.zero) (f g : Pt K) (e : (polyR K).mul f g = (polyR K).one) :
    f ≠ (polyR K).zero := fun h0 => h10 (by
  have e1 := congrArg (evP K K.zero) e
  rw [h0, evP_mul, evP_one] at e1
  exact e1.symm.trans (by show K.mul K.zero _ = K.zero; lib_ring))

theorem const_of_len_one (f : Pt K) (h : f.1.length = 0 + 1) : ∃ c : R, f = Cp K c := by
  cases hf : f.1 with
  | nil => rw [hf] at h; exact absurd h (fun e => nomatch e)
  | cons c t =>
    cases t with
    | nil => exact ⟨c, (emb_self K f).symm.trans (by rw [hf]; rfl)⟩
    | cons d u => rw [hf] at h; exact absurd (Nat.succ.inj h) (fun e => nomatch e)

/-- **Units of R[x] are constant units.** -/
theorem unit_const (hK : NoZD K) (h10 : K.one ≠ K.zero) (f g : Pt K) (e : (polyR K).mul f g = (polyR K).one) :
    ∃ c d : R, f = Cp K c ∧ g = Cp K d ∧ K.mul c d = K.one := by
  have e' : (polyR K).mul g f = (polyR K).one := by rw [← e]; lib_ring
  cases len_pos K f (ne_zero_of_mul_one K h10 f g e) with
  | intro n hn =>
    cases len_pos K g (ne_zero_of_mul_one K h10 g f e') with
    | intro m hm =>
      have hl := len_mul K hK f g n m hn hm
      rw [e, len_one K hK h10] at hl
      cases n with
      | succ n => exact absurd (Nat.succ.inj hl) (fun h => nomatch h)
      | zero =>
        cases m with
        | succ m => exact absurd (Nat.succ.inj hl) (fun h => nomatch h)
        | zero =>
          cases const_of_len_one K f hn with
          | intro c hc =>
            cases const_of_len_one K g hm with
            | intro d hd =>
              refine ⟨c, d, hc, hd, ?_⟩
              have e1 := congrArg (evP K K.zero) e
              rw [evP_mul, evP_one, hc, hd, evP_C, evP_C] at e1
              exact e1

theorem const_unit (c d : R) (h : K.mul c d = K.one) : (polyR K).mul (Cp K c) (Cp K d) = (polyR K).one := by
  rw [LibPtChebDemo.Cp_mul, h]; rfl

end LibPtUnits

#print axioms LibPtUnits.len_one
#print axioms LibPtUnits.ne_zero_of_mul_one
#print axioms LibPtUnits.const_of_len_one
#print axioms LibPtUnits.unit_const
#print axioms LibPtUnits.const_unit
