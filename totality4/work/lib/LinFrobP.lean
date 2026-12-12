/-
  lib/LinFrobP.lean — T46 shared library: additive polynomials are Frobenius-semilinear in characteristic p:
    lin_frob     (L_c(a))^p = L_(c^p)(a^p)      (c^p coefficientwise)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtLinSep

namespace LibLinFrobP
open DetChain LibRing LibLinPolyP

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **(L_c(a))^p = L_(c^p)(a^p).** -/
theorem lin_frob : ∀ (c : List R) (a : R),
    pw K (linEv K k c a) (k + 1) = linEv K k (c.map (fun x => pw K x (k + 1))) (pw K a (k + 1))
  | [], _ => LibPtFrob.fr_zero K k
  | c :: cs, a => by
    show pw K (K.add (K.mul c a) (linEv K k cs (pw K a (k + 1)))) (k + 1) =
      K.add (K.mul (pw K c (k + 1)) (pw K a (k + 1)))
        (linEv K k (cs.map (fun x => pw K x (k + 1))) (pw K (pw K a (k + 1)) (k + 1)))
    rw [LibFrob.frob_add K k hp hc, LibEuler.mul_pw_r, lin_frob cs]

end LibLinFrobP

#print axioms LibLinFrobP.lin_frob
