/-
  lib/ORingJensen.lean — T46 shared library, cycle 174: Jensen's inequality in the ORing order.

    ConvexO f        ∀ x y t, 0 ≤ t ≤ 1 ⇒ f(t x + (1−t) y) ≤ t f(x) + (1−t) f(y)   (O.le)
    jensen_O         weights ≥ 0, sum ≠ 0 ⇒ f(Σ wᵢxᵢ / Σ wᵢ) ≤ Σ wᵢ f(xᵢ) / Σ wᵢ        (inverse inv)
  Lean 4 core only, no axioms.
-/
import lib.ORingField
import lib.Jensen

namespace LibORJ
open DetChain LibRing LibCS LibGron LibJensen

variable {R : Type} [DecidableEq R] (K : CRing R) (O : YMChain.ORing K)

def ConvexO (f : R → R) : Prop :=
  ∀ x y t, O.le K.zero t → O.le K.zero (sub K K.one t) →
    O.le (f (K.add (K.mul t x) (K.mul (sub K K.one t) y))) (K.add (K.mul t (f x)) (K.mul (sub K K.one t) (f y)))

variable (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)

include hinv in
theorem jensen_O (f : R → R) (hf : ConvexO K O f) (l : List (R × R)) (hw : ∀ p, p ∈ l → O.le K.zero p.1)
    (hW : sW K l ≠ K.zero) :
    O.le (f (K.mul (sG K id l) (inv (sW K l)))) (K.mul (sG K f l) (inv (sW K l))) :=
  LibORB.toO K O (jensen K (LibORB.posOf K O) (LibORF.ofORing K O inv hinv) f
    (fun x y t h1 h2 => LibORB.ofO K O (hf x y t h1 h2)) l hw hW)

end LibORJ

#print axioms LibORJ.jensen_O
