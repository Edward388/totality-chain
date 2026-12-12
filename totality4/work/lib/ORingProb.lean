/-
  lib/ORingProb.lean — T46 shared library, cycle 175: Markov and Chebyshev in the ORing order (counting form).

    markov_O      p x ⇒ a ≤ f x, 0 ≤ f ⇒ a · #{p} ≤ Σ f        (O.le)
    chebyshev_O   p x ⇒ a² ≤ (f x − μ)² ⇒ a² · #{p} ≤ Σ (f − μ)²
  Lean 4 core only, no axioms.
-/
import lib.ORingBridge
import lib.FinProb

namespace LibORP
open DetChain LibRing LibCS LibGron LibSum LibFinProb

variable {R : Type} (K : CRing R) (O : YMChain.ORing K) {A : Type}

theorem markov_O (f : A → R) (p : A → Bool) (a : R) (hf : ∀ x, O.le K.zero (f x))
    (hp : ∀ x, p x = true → O.le a (f x)) (l : List A) :
    O.le (K.mul a (cntK K p l)) (sum (toSemi K) f l) :=
  LibORB.toO K O (markov K (LibORB.posOf K O) f p a hf (fun x h => LibORB.ofO K O (hp x h)) l)

theorem chebyshev_O (f : A → R) (μ a : R) (p : A → Bool)
    (hp : ∀ x, p x = true → O.le (K.mul a a) (K.mul (sub K (f x) μ) (sub K (f x) μ))) (l : List A) :
    O.le (K.mul (K.mul a a) (cntK K p l)) (sum (toSemi K) (fun x => K.mul (sub K (f x) μ) (sub K (f x) μ)) l) :=
  LibORB.toO K O (chebyshev K (LibORB.posOf K O) f μ a p (fun x h => LibORB.ofO K O (hp x h)) l)

end LibORP

#print axioms LibORP.markov_O
#print axioms LibORP.chebyshev_O
