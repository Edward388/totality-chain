/-
  lib/ConjList.lean — T46 shared library: the list of Frobenius conjugates [c, c^p, …, c^(p^(e−1))]:
    conjL c e        c :: conjL (c^p) (e−1)
    len_conjL        length e
    conjL_snoc       conjL c (e+1) = conjL c e ++ [c^(p^e)]
    map_fr_conjL     (conjL c e).map (·^p) = conjL (c^p) e
    conjL_rot        c^(p^(e+1)) = c ⇒ conjL (c^p) (e+1) = conjL (c^p) e ++ [c]   (rotation)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjSum

namespace LibConjList
open DetChain LibRing LibPtFrob

variable {R : Type} (K : CRing R) (k : Nat)

def conjL (c : R) : Nat → List R
  | 0 => []
  | e + 1 => c :: conjL (fr K k c) e

theorem len_conjL : ∀ (e : Nat) (c : R), (conjL K k c e).length = e
  | 0, _ => rfl
  | e + 1, c => by show (conjL K k (fr K k c) e).length + 1 = e + 1; rw [len_conjL e]

theorem conjL_snoc : ∀ (e : Nat) (c : R), conjL K k c (e + 1) = conjL K k c e ++ [pw K c ((k + 1) ^ e)]
  | 0, c => by show [c] = [pw K c 1]; rw [LibPtFrobRoot.pw_one]
  | e + 1, c => by
    show c :: conjL K k (fr K k c) (e + 1) = c :: (conjL K k (fr K k c) e ++ [pw K c ((k + 1) ^ (e + 1))])
    rw [conjL_snoc e (fr K k c), LibPtFrobIter.pw_succ', LibEuler.pw_mul_r]; rfl

theorem map_fr_conjL : ∀ (e : Nat) (c : R), (conjL K k c e).map (fr K k) = conjL K k (fr K k c) e
  | 0, _ => rfl
  | e + 1, c => by
    show fr K k c :: (conjL K k (fr K k c) e).map (fr K k) = fr K k c :: conjL K k (fr K k (fr K k c)) e
    rw [map_fr_conjL e (fr K k c)]

theorem conjL_rot (c : R) (e : Nat) (h : pw K c ((k + 1) ^ (e + 1)) = c) :
    conjL K k (fr K k c) (e + 1) = conjL K k (fr K k c) e ++ [c] := by
  rw [conjL_snoc K k e (fr K k c)]
  show _ ++ [pw K (pw K c (k + 1)) ((k + 1) ^ e)] = _
  rw [← LibEuler.pw_mul_r, ← LibPtFrobIter.pw_succ', h]

end LibConjList

#print axioms LibConjList.len_conjL
#print axioms LibConjList.conjL_snoc
#print axioms LibConjList.map_fr_conjL
#print axioms LibConjList.conjL_rot
