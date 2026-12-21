/-
  lib/FreSum.lean — T46 shared library: the iterated Frobenius of a sum, in characteristic p:
    fre_sum     (Σ a_i)^(p^e) = Σ a_i^(p^e)            (list sum, any ring with castN p = 0)
    freT_sum    the same in R[x]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtLucas

namespace LibFreSum
open DetChain LibRing LibSum LibPolyCRing

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **(Σ a_i)^(p^e) = Σ a_i^(p^e).** -/
theorem fre_sum {A : Type} (f : A → R) (l : List A) : ∀ e : Nat,
    pw K (sum (toSemi K) f l) ((k + 1) ^ e) = sum (toSemi K) (fun a => pw K (f a) ((k + 1) ^ e)) l
  | 0 => by
    rw [show (k + 1) ^ 0 = 1 from rfl, LibPtFrobRoot.pw_one]
    exact sum_ext (toSemi K) _ _ (fun a => (LibPtFrobRoot.pw_one K (f a)).symm) l
  | e + 1 => by
    rw [show (k + 1) ^ (e + 1) = (k + 1) ^ e * (k + 1) from rfl, LibEuler.pw_mul_r, fre_sum f l e,
      LibFrob.frob_sum K k hp hc]
    exact sum_ext (toSemi K) _ _ (fun a => (LibEuler.pw_mul_r K (f a) ((k + 1) ^ e) (k + 1)).symm) l

include hp hc in
/-- The same in R[x]. -/
theorem freT_sum [DecidableEq R] {A : Type} (f : A → Pt K) (l : List A) (e : Nat) :
    pw (polyR K) (sum (toSemi (polyR K)) f l) ((k + 1) ^ e)
      = sum (toSemi (polyR K)) (fun a => pw (polyR K) (f a) ((k + 1) ^ e)) l :=
  fre_sum (polyR K) k hp (LibPtFrob.char_polyR K k hc) f l e

end LibFreSum

#print axioms LibFreSum.fre_sum
#print axioms LibFreSum.freT_sum
