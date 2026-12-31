/-
  lib/FixSub.lean — T46 shared library (G1614): in a commutative ring of characteristic p (prime), the elements fixed by
  x ↦ x^(p^e) form a subring.

    frob_add_e     (x + y)^(p^e) = x^(p^e) + y^(p^e)
    frob_neg_e     (−x)^(p^e) = −x^(p^e)
    Fix e          {x // x^(p^e) = x}
    fixR e         CRing (Fix e) (operations of K on values)
    val_pw / val_castN / fix_nozd    values of powers and integers; no zero divisors inherited
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobCastZ
import lib.Euler

namespace LibFixSub
open DetChain LibRing

variable {R : Type} (K : CRing R) (p1 : Nat) (hp : LibZp.Prime1 p1) (hc : castN K (p1 + 1) = K.zero)

include hp hc in
theorem frob_add_e : ∀ e (x y : R), pw K (K.add x y) ((p1 + 1) ^ e) = K.add (pw K x ((p1 + 1) ^ e)) (pw K y ((p1 + 1) ^ e))
  | 0, x, y => by
    show K.mul K.one (K.add x y) = K.add (K.mul K.one x) (K.mul K.one y); lib_ring
  | e + 1, x, y => by
    rw [show (p1 + 1) ^ (e + 1) = (p1 + 1) ^ e * (p1 + 1) from rfl, LibEuler.pw_mul_r, LibEuler.pw_mul_r, LibEuler.pw_mul_r,
      frob_add_e e x y, LibFrob.frob_add K p1 hp hc]

include hp hc in
theorem frob_neg_e : ∀ e (x : R), pw K (K.neg x) ((p1 + 1) ^ e) = K.neg (pw K x ((p1 + 1) ^ e))
  | 0, x => by show K.mul K.one (K.neg x) = K.neg (K.mul K.one x); lib_ring
  | e + 1, x => by
    rw [show (p1 + 1) ^ (e + 1) = (p1 + 1) ^ e * (p1 + 1) from rfl, LibEuler.pw_mul_r, LibEuler.pw_mul_r, frob_neg_e e x,
      LibFrobCastZ.neg_pw K p1 hp hc]

theorem pw_zero_pos : ∀ e, pw K K.zero ((p1 + 1) ^ e) = K.zero
  | 0 => by show K.mul K.one K.zero = K.zero; lib_ring
  | e + 1 => by
    rw [show (p1 + 1) ^ (e + 1) = (p1 + 1) ^ e * (p1 + 1) from rfl, LibEuler.pw_mul_r, pw_zero_pos e]
    exact LibFrobCastZ.pw_zero_succ K p1

/-- elements fixed by x ↦ x^(p^e) -/
def Fix (e : Nat) : Type := {x : R // pw K x ((p1 + 1) ^ e) = x}

include hp hc in
/-- **The fixed subring.** -/
def fixR (e : Nat) : CRing (Fix K p1 e) where
  add a b := ⟨K.add a.1 b.1, by rw [frob_add_e K p1 hp hc e, a.2, b.2]⟩
  mul a b := ⟨K.mul a.1 b.1, by rw [LibEuler.mul_pw_r, a.2, b.2]⟩
  neg a := ⟨K.neg a.1, by rw [frob_neg_e K p1 hp hc e, a.2]⟩
  zero := ⟨K.zero, pw_zero_pos K p1 e⟩
  one := ⟨K.one, LibFermat.pw_one K _⟩
  add_assoc a b c := Subtype.ext (K.add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (K.add_comm a.1 b.1)
  zero_add a := Subtype.ext (K.zero_add a.1)
  add_neg a := Subtype.ext (K.add_neg a.1)
  mul_assoc a b c := Subtype.ext (K.mul_assoc a.1 b.1 c.1)
  mul_comm a b := Subtype.ext (K.mul_comm a.1 b.1)
  one_mul a := Subtype.ext (K.one_mul a.1)
  distrib a b c := Subtype.ext (K.distrib a.1 b.1 c.1)

theorem val_pw (e : Nat) (a : Fix K p1 e) : ∀ n, (pw (fixR K p1 hp hc e) a n).1 = pw K a.1 n
  | 0 => rfl
  | n + 1 => by
    show K.mul (pw (fixR K p1 hp hc e) a n).1 a.1 = K.mul (pw K a.1 n) a.1
    rw [val_pw e a n]

theorem val_castN (e : Nat) : ∀ n, (castN (fixR K p1 hp hc e) n).1 = castN K n
  | 0 => rfl
  | n + 1 => by
    show K.add K.one (castN (fixR K p1 hp hc e) n).1 = K.add K.one (castN K n)
    rw [val_castN e n]

theorem fix_nozd (hK : NoZD K) (e : Nat) : NoZD (fixR K p1 hp hc e) := fun a b h =>
  match hK a.1 b.1 (congrArg Subtype.val h) with
  | Or.inl h1 => Or.inl (Subtype.ext h1)
  | Or.inr h2 => Or.inr (Subtype.ext h2)

theorem fix_char (e : Nat) : castN (fixR K p1 hp hc e) (p1 + 1) = (fixR K p1 hp hc e).zero :=
  Subtype.ext ((val_castN K p1 hp hc e (p1 + 1)).trans hc)

end LibFixSub

#print axioms LibFixSub.frob_add_e
#print axioms LibFixSub.fixR
#print axioms LibFixSub.val_pw
#print axioms LibFixSub.fix_nozd
#print axioms LibFixSub.fix_char

#print axioms LibFixSub.frob_neg_e
#print axioms LibFixSub.pw_zero_pos
#print axioms LibFixSub.val_castN
