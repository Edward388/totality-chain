/-
  lang/SubRing — T49 (residue fields without extensions): **the corner ring uE = {y | uy = y} of an idempotent u**,
  a commutative ring with unit u (E any commutative ring).
    sub                       the ring structure
    nsm_val, pw_val, char_sub (k·y).val = k·y.val, (y^(k+1)).val = y.val^(k+1), q·1 = 0 in E ⇒ q·u = 0 in uE
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Frobenius
import lib.RingTac

namespace SubRing

open FTAChain DetChain Frobenius

variable {S : Type} (E : CRing S) (u : S) (hu : E.mul u u = u)

/-- **uE as a commutative ring with unit u.** -/
def sub (hu : E.mul u u = u) : CRing {y : S // E.mul u y = y} where
  add := fun a b => ⟨E.add a.1 b.1, by rw [E.distrib, a.2, b.2]⟩
  mul := fun a b => ⟨E.mul a.1 b.1, by rw [← E.mul_assoc, a.2]⟩
  neg := fun a => ⟨E.neg a.1, by
    have e : E.mul u (E.neg a.1) = E.neg (E.mul u a.1) := by lib_ring
    rw [e, a.2]⟩
  zero := ⟨E.zero, DetChain.mul_zero E u⟩
  one := ⟨u, hu⟩
  add_assoc := fun a b c => Subtype.ext (E.add_assoc a.1 b.1 c.1)
  add_comm := fun a b => Subtype.ext (E.add_comm a.1 b.1)
  zero_add := fun a => Subtype.ext (E.zero_add a.1)
  add_neg := fun a => Subtype.ext (E.add_neg a.1)
  mul_assoc := fun a b c => Subtype.ext (E.mul_assoc a.1 b.1 c.1)
  mul_comm := fun a b => Subtype.ext (E.mul_comm a.1 b.1)
  one_mul := fun a => Subtype.ext a.2
  distrib := fun a b c => Subtype.ext (E.distrib a.1 b.1 c.1)

theorem nsm_val (y : {y : S // E.mul u y = y}) : ∀ k, (nsm (sub E u hu) k y).1 = nsm E k y.1
  | 0 => rfl
  | k + 1 => by
    show E.add (nsm (sub E u hu) k y).1 y.1 = E.add (nsm E k y.1) y.1
    rw [nsm_val y k]

theorem pw_val (y : {y : S // E.mul u y = y}) : ∀ k, (pw (sub E u hu) y (k + 1)).1 = pw E y.1 (k + 1)
  | 0 => by
    show E.mul u y.1 = E.mul E.one y.1
    rw [y.2, E.one_mul]
  | k + 1 => by
    show E.mul (pw (sub E u hu) y (k + 1)).1 y.1 = E.mul (pw E y.1 (k + 1)) y.1
    rw [pw_val y k]

theorem char_sub (q : Nat) (hq : nsm E q E.one = E.zero) : nsm (sub E u hu) q (sub E u hu).one = (sub E u hu).zero :=
  Subtype.ext (by
    rw [nsm_val]
    show nsm E q u = E.zero
    rw [nsm_eq_mul, hq, DetChain.zero_mul'])

end SubRing

#print axioms SubRing.sub
#print axioms SubRing.nsm_val
#print axioms SubRing.pw_val
#print axioms SubRing.char_sub
