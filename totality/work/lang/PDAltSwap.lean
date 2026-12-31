/-
  lang/PDAltSwap — SC_MAP step S4d (base case H_n(Δ, ∂Δ), graded model): an antisymmetric cochain (sign change under
  every adjacent transposition, lang/PDAlt) changes sign under the transposition of any two entries:
      ψ(p a m b r) = −ψ(p b m a r)        for every middle list m                               (alt_swap)
  by induction on m (m = [] is the adjacent case; lang/PDAltRep.alt_rev3 is m = [c]). So ψ is alternating for all
  transpositions, hence ψ(σ·u) = sign(σ) ψ(u) for every permutation: the top class of the alternating complex is fixed
  by its value on one ordering of the vertices.
    alt_swap
  Lean 4 core plus lang/PDAlt; proofs by hand (lib_ring), no axioms.
-/
import lang.PDAlt

namespace PDAltSwap

open DetChain LibRing LibSum

section
variable {R : Type} (K : CRing R)

/-- **an antisymmetric cochain changes sign under any transposition.** -/
theorem alt_swap (ψ : List Nat → R) (hψ : ∀ (p r : List Nat) (c e : Nat), ψ (p ++ c :: e :: r) = K.neg (ψ (p ++ e :: c :: r))) (m : List Nat) :
    ∀ (p r : List Nat) (a b : Nat), ψ (p ++ a :: (m ++ b :: r)) = K.neg (ψ (p ++ b :: (m ++ a :: r))) := by
  induction m with
  | nil =>
    intro p r a b
    exact hψ p r a b
  | cons c m ih =>
    intro p r a b
    have e1 : p ++ c :: a :: (m ++ b :: r) = (p ++ [c]) ++ a :: (m ++ b :: r) := (app_assoc p [c] (a :: (m ++ b :: r))).symm
    have e2 : p ++ c :: b :: (m ++ a :: r) = (p ++ [c]) ++ b :: (m ++ a :: r) := (app_assoc p [c] (b :: (m ++ a :: r))).symm
    show ψ (p ++ a :: c :: (m ++ b :: r)) = K.neg (ψ (p ++ b :: c :: (m ++ a :: r)))
    rw [hψ p (m ++ b :: r) a c, e1, ih (p ++ [c]) r a b, ← e2, hψ p (m ++ a :: r) c b]
    lib_ring

end

end PDAltSwap

#print axioms PDAltSwap.alt_swap
