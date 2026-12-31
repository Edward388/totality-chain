/-
  lang/PDAltRep — SC_MAP step S4d (base case H_n(Δ, ∂Δ), graded model): consequences of antisymmetry for the
  alternating cochains of lang/PDAlt. If ψ changes sign under every adjacent transposition, then
      ψ(p a a r) = 0                    when 2 is invertible                                     (alt_rep)
      ψ(p a b c r) = −ψ(p c b a r)      (the transposition of a and c, three adjacent swaps)       (alt_rev3)
  so an antisymmetric cochain vanishes on degenerate simplices (it is normalized, lang/PDNorm) and changes sign under
  the transposition of entries two apart: steps toward "the top class is one value times the sign of the ordering".
    alt_rep, alt_rev3
  Lean 4 core plus lang/PDAlt; proofs by hand (lib_ring), no axioms.
-/
import lang.PDAlt

namespace PDAltRep

open DetChain LibRing LibSum

section
variable {R : Type} (K : CRing R)

/-- **an antisymmetric cochain vanishes on a repeated adjacent entry (2 invertible).** -/
theorem alt_rep (ψ : List Nat → R) (hψ : ∀ (p r : List Nat) (c e : Nat), ψ (p ++ c :: e :: r) = K.neg (ψ (p ++ e :: c :: r))) (i2 : R) (h2 : K.mul i2 (K.add K.one K.one) = K.one)
    (p r : List Nat) (a : Nat) : ψ (p ++ a :: a :: r) = K.zero := by
  have h := hψ p r a a
  generalize ψ (p ++ a :: a :: r) = t at h ⊢
  calc t = K.mul (K.mul i2 (K.add K.one K.one)) t := by
        rw [h2]
        lib_ring
    _ = K.mul i2 (K.add t t) := by lib_ring
    _ = K.mul i2 (K.add t (K.neg t)) := by rw [← h]
    _ = K.zero := by lib_ring

/-- **the transposition of entries two apart changes the sign.** -/
theorem alt_rev3 (ψ : List Nat → R) (hψ : ∀ (p r : List Nat) (c e : Nat), ψ (p ++ c :: e :: r) = K.neg (ψ (p ++ e :: c :: r))) (p r : List Nat) (a b c : Nat) :
    ψ (p ++ a :: b :: c :: r) = K.neg (ψ (p ++ c :: b :: a :: r)) := by
  have e1 : p ++ b :: a :: c :: r = (p ++ [b]) ++ a :: c :: r := (app_assoc p [b] (a :: c :: r)).symm
  have e2 : p ++ b :: c :: a :: r = (p ++ [b]) ++ c :: a :: r := (app_assoc p [b] (c :: a :: r)).symm
  rw [hψ p (c :: r) a b, e1, hψ (p ++ [b]) r a c, ← e2, hψ p (a :: r) b c]
  lib_ring

end

end PDAltRep

#print axioms PDAltRep.alt_rep
#print axioms PDAltRep.alt_rev3
