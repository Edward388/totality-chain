/-
  lib/CharSum.lean — T46 shared library, cycle 38: sums of multiplicative characters (values in any integral domain).

  p = 2m + 3 prime, 𝔽_p = LibMod.znR (k m), value ring K : CRing R (integral domain):
    IsChar K χ            χ(xy) = χ(x)χ(y), χ(0) = 0, χ(1) = 1
    char_sum_zero         if some g has χ(g) ≠ 1 then Σ_a χ(a) = 0
    char_sum_shift        Σ_a f(a + t) = Σ_a f(a)          (for any function)
    char_sum_unit         c ≠ 0 ⇒ Σ_a f(c a) = Σ_a f(a)
    leg_isChar            the Legendre symbol (integer-valued) is a character — cycle 32's leg_sum_zero is a special case
  applies as is to cubic/quartic characters (values in an integral domain such as 𝔽_p, ℤ[ω], ℤ[i]). Reindexing is lib/LegSum.reindex_bij.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadSum

namespace LibChar
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum

variable (m : Nat) (hp : Prime1 (k m))
variable {R : Type} (K : CRing R)

structure IsChar (χ : ZN (k m) → R) : Prop where
  mul : ∀ x y, χ ((znR (k m)).mul x y) = K.mul (χ x) (χ y)
  zero : χ (znR (k m)).zero = K.zero
  one : χ (znR (k m)).one = K.one

include hp

/-- Multiplicative reindexing: c ≠ 0 ⇒ Σ_a f(c a) = Σ_a f(a). -/
theorem char_sum_unit (c : ZN (k m)) (hc : c ≠ (znR (k m)).zero) (f : ZN (k m) → R) :
    sum (toSemi K) (fun a => f ((znR (k m)).mul c a)) (allZN m) = sum (toSemi K) f (allZN m) := by
  let F := znR (k m)
  obtain ⟨ci, hci⟩ := zp_inv (k m) hp c hc
  have hci' : F.mul ci c = F.one := by rw [F.mul_comm]; exact hci
  exact reindex_bij (toSemi K) (allZN m) (onehot_allZN m _) (F.mul c) (F.mul ci)
    (fun x => by rw [← F.mul_assoc, hci, F.one_mul]) (fun x => by rw [← F.mul_assoc, hci', F.one_mul]) f

omit hp in
/-- Additive reindexing: Σ_a f(a + t) = Σ_a f(a). -/
theorem char_sum_shift (t : ZN (k m)) (f : ZN (k m) → R) :
    sum (toSemi K) (fun a => f ((znR (k m)).add a t)) (allZN m) = sum (toSemi K) f (allZN m) := by
  let F := znR (k m)
  exact reindex_bij (toSemi K) (allZN m) (onehot_allZN m _) (fun a => F.add a t) (fun a => sub F a t)
    (fun x => by show F.add (sub F x t) t = x; lib_ring) (fun x => by show sub F (F.add x t) t = x; lib_ring) f

/-- **Character sum.** g ≠ 0, χ(g) ≠ 1 ⇒ Σ_a χ(a) = 0. -/
theorem char_sum_zero (hK : NoZD K) (χ : ZN (k m) → R) (hχ : IsChar m K χ)
    (g : ZN (k m)) (hg0 : g ≠ (znR (k m)).zero) (hg : χ g ≠ K.one) : sum (toSemi K) χ (allZN m) = K.zero := by
  let F := znR (k m)
  -- S = Σ χ(g a) = χ(g) S
  have e : sum (toSemi K) χ (allZN m) = K.mul (χ g) (sum (toSemi K) χ (allZN m)) :=
    calc sum (toSemi K) χ (allZN m) = sum (toSemi K) (fun a => χ (F.mul g a)) (allZN m) := (char_sum_unit m hp K g hg0 χ).symm
      _ = sum (toSemi K) (fun a => K.mul (χ g) (χ a)) (allZN m) := sum_ext (toSemi K) _ _ (fun a => hχ.mul g a) _
      _ = K.mul (χ g) (sum (toSemi K) χ (allZN m)) := (mul_sum (toSemi K) (χ g) χ (allZN m)).symm
  have e2 : K.mul (sub K (χ g) K.one) (sum (toSemi K) χ (allZN m)) = K.zero := by
    have : K.mul (sub K (χ g) K.one) (sum (toSemi K) χ (allZN m))
        = sub K (K.mul (χ g) (sum (toSemi K) χ (allZN m))) (sum (toSemi K) χ (allZN m)) := by lib_ring
    rw [this, ← e]; lib_ring
  cases hK _ _ e2 with
  | inl h => exact absurd (LibVieta.sub_zero_eq K _ _ h) hg
  | inr h => exact h

/-- The integer-valued Legendre symbol is a character. -/
theorem leg_isChar : IsChar m LibInt.intR (LibLeg.leg m) where
  mul x y := LibLeg.leg_mul m hp x y
  zero := LibLeg.leg_zero m
  one := by
    apply LibLeg.leg_one m
    · intro e
      have := congrArg Subtype.val e
      have e1 : ((znR (k m)).one).val = 1 := val_mk m 1 (one_lt m)
      rw [e1] at this; exact Nat.noConfusion this
    · exact LibFermat.pw_one (znR (k m)) (m + 1)

end LibChar

#print axioms LibChar.char_sum_unit
#print axioms LibChar.char_sum_shift
#print axioms LibChar.char_sum_zero
#print axioms LibChar.leg_isChar
