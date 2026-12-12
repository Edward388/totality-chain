/-
  lib/IrrDomain.lean — T46 shared library: an irreducible polynomial over a field is prime (agent1 number fields
  Q[x]/(g), agent2 BSD E1c-2 "K = Q[t]/(g) is a domain"). Built on agent1's lang/ResEuclid (extended Euclid over a
  field with a zero test, polynomials as trimmed coefficient lists in polRing).
  Abstract ring algebra (any commutative ring P), then the polynomial case:
    Irr g          g = d e ⇒ d is a unit or e is a unit
    irr_split      a p + b g = d, p = d u, g = d v  ⇒  g ∣ p  or  x p + y g = 1 for some x, y
    irr_prime      the same data for p, and g ∣ p q  ⇒  g ∣ p or g ∣ q
    irr_split_pol  for polynomials over a field (xg with enough steps): g ∣ p or p is invertible modulo g
    irr_prime_pol  Euclid's lemma: g irreducible, g ∣ p q ⇒ g ∣ p or g ∣ q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.ResEuclid

namespace LibIrrDomain
open DetChain LibRing

section Abstract
variable {P : Type} (K : CRing P)

def Unit' (d : P) : Prop := Exists fun w => K.mul d w = K.one
def Dvd' (g p : P) : Prop := Exists fun s => p = K.mul g s
def Irr (g : P) : Prop := ∀ d e, g = K.mul d e → Unit' K d ∨ Unit' K e

/-- **g ∣ p, or p is invertible modulo g.** -/
theorem irr_split (g p a b d u v : P) (hirr : Irr K g) (hb : K.add (K.mul a p) (K.mul b g) = d)
    (hu : p = K.mul d u) (hv : g = K.mul d v) :
    Dvd' K g p ∨ Exists fun x => Exists fun y => K.add (K.mul x p) (K.mul y g) = K.one :=
  match hirr d v hv with
  | Or.inl ⟨w, hw⟩ => Or.inr ⟨K.mul a w, K.mul b w, by
      have e : K.add (K.mul (K.mul a w) p) (K.mul (K.mul b w) g) = K.mul (K.add (K.mul a p) (K.mul b g)) w := by lib_ring
      rw [e, hb, hw]⟩
  | Or.inr ⟨w, hw⟩ => Or.inl ⟨K.mul w u, by
      have e : K.mul g w = d := by
        rw [hv]
        have e2 : K.mul (K.mul d v) w = K.mul d (K.mul v w) := by lib_ring
        rw [e2, hw]; lib_ring
      rw [hu, ← e]; lib_ring⟩

/-- **Euclid's lemma from the split.** -/
theorem irr_prime (g p q : P) (h : Dvd' K g p ∨ Exists fun x => Exists fun y => K.add (K.mul x p) (K.mul y g) = K.one)
    (hpq : Dvd' K g (K.mul p q)) : Dvd' K g p ∨ Dvd' K g q :=
  match h with
  | Or.inl hp => Or.inl hp
  | Or.inr ⟨x, y, hxy⟩ => Or.inr (by
      obtain ⟨s, hs⟩ := hpq
      refine ⟨K.add (K.mul x s) (K.mul y q), ?_⟩
      calc q = K.mul (K.add (K.mul x p) (K.mul y g)) q := by rw [hxy]; lib_ring
        _ = K.add (K.mul x (K.mul p q)) (K.mul (K.mul y g) q) := by lib_ring
        _ = K.mul g (K.add (K.mul x s) (K.mul y q)) := by rw [hs]; lib_ring)

end Abstract

section Pol
variable {R : Type} (K : CRing R) (F : ResEuclid.FieldT K)

local notation "PR" => Found.Mot60.polRing K F.Z
local notation "mkP" => Found.Mot60.mk K F.Z

/-- **Polynomials over a field: an irreducible g divides p or p is invertible modulo g** (n ≥ |g| Euclid steps). -/
theorem irr_split_pol (n : Nat) (p g : List R) (hn : g.length ≤ n) (hirr : Irr PR (mkP g)) :
    Dvd' PR (mkP g) (mkP p) ∨ Exists fun x => Exists fun y => (Found.Mot60.polRing K F.Z).add ((Found.Mot60.polRing K F.Z).mul x (mkP p)) ((Found.Mot60.polRing K F.Z).mul y (mkP g)) = (Found.Mot60.polRing K F.Z).one :=
  match ResEuclid.xg_dvd K F n p g hn with
  | ⟨u, v, hu, hv⟩ => irr_split PR (mkP g) (mkP p) _ _ _ u v hirr (ResEuclid.xg_bezout K F n p g) hu hv

/-- **Euclid's lemma for polynomials over a field.** -/
theorem irr_prime_pol (n : Nat) (p q g : List R) (hn : g.length ≤ n) (hirr : Irr PR (mkP g))
    (hpq : Dvd' PR (mkP g) ((Found.Mot60.polRing K F.Z).mul (mkP p) (mkP q))) : Dvd' PR (mkP g) (mkP p) ∨ Dvd' PR (mkP g) (mkP q) :=
  irr_prime PR (mkP g) (mkP p) (mkP q) (irr_split_pol K F n p g hn hirr) hpq

end Pol

end LibIrrDomain

#print axioms LibIrrDomain.irr_split
#print axioms LibIrrDomain.irr_prime
#print axioms LibIrrDomain.irr_split_pol
#print axioms LibIrrDomain.irr_prime_pol
