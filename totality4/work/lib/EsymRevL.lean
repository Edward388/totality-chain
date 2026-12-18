/-
  lib/EsymRevL.lean — T46 shared library: the elementary symmetric sums of lib/Newton.esym do not change when the
  list is reversed. (The reversal is defined here by append, rv, so that no core List lemma is needed.)
    esym_nil_zero  e_0(L) = 1 for every list
    swap2          x e_k(L) + y e_k(x :: L) = y e_k(L) + x e_k(y :: L)
    esym_snoc      e_k(L ++ [x]) = e_k(x :: L)
    esym_rv        e_k(rv L) = e_k(L)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymDual

namespace LibEsymRevL
open DetChain LibRing LibNewton

section
variable {V : Type} (K : CRing V)

theorem esym_nil_zero : ∀ L : List V, esym K L 0 = K.one
  | [] => rfl
  | _ :: _ => rfl

/-- **Exchanging the two heads.** -/
theorem swap2 (x y : V) : ∀ (L : List V) (k : Nat),
    K.add (K.mul x (esym K L k)) (K.mul y (esym K (x :: L) k))
      = K.add (K.mul y (esym K L k)) (K.mul x (esym K (y :: L) k))
  | L, 0 => by
    rw [esym_nil_zero K L, esym_nil_zero K (x :: L), esym_nil_zero K (y :: L)]
    lib_ring
  | L, k + 1 => by
    show K.add (K.mul x (esym K L (k + 1)))
        (K.mul y (K.add (esym K L (k + 1)) (K.mul x (esym K L k))))
      = K.add (K.mul y (esym K L (k + 1)))
        (K.mul x (K.add (esym K L (k + 1)) (K.mul y (esym K L k))))
    lib_ring

/-- **Moving the last entry to the front.** -/
theorem esym_snoc (x : V) : ∀ (L : List V) (k : Nat), esym K (L ++ [x]) k = esym K (x :: L) k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | y :: L, k + 1 => by
    show K.add (esym K (L ++ [x]) (k + 1)) (K.mul y (esym K (L ++ [x]) k))
      = K.add (esym K (y :: L) (k + 1)) (K.mul x (esym K (y :: L) k))
    rw [esym_snoc x L (k + 1), esym_snoc x L k]
    show K.add (K.add (esym K L (k + 1)) (K.mul x (esym K L k))) (K.mul y (esym K (x :: L) k))
      = K.add (K.add (esym K L (k + 1)) (K.mul y (esym K L k))) (K.mul x (esym K (y :: L) k))
    rw [show K.add (K.add (esym K L (k + 1)) (K.mul x (esym K L k))) (K.mul y (esym K (x :: L) k))
        = K.add (esym K L (k + 1))
          (K.add (K.mul x (esym K L k)) (K.mul y (esym K (x :: L) k))) from by lib_ring,
      swap2 K x y L k]
    lib_ring

/-- Reversal by append. -/
def rv : List V → List V
  | [] => []
  | x :: L => rv L ++ [x]

/-- **Reversing a list does not change its symmetric sums.** -/
theorem esym_rv : ∀ (L : List V) (k : Nat), esym K (rv L) k = esym K L k
  | [], _ => rfl
  | x :: L, k => by
    show esym K (rv L ++ [x]) k = esym K (x :: L) k
    rw [esym_snoc K x (rv L) k]
    show esym K (x :: rv L) k = esym K (x :: L) k
    cases k with
    | zero => rfl
    | succ k =>
      show K.add (esym K (rv L) (k + 1)) (K.mul x (esym K (rv L) k))
        = K.add (esym K L (k + 1)) (K.mul x (esym K L k))
      rw [esym_rv L (k + 1), esym_rv L k]
end

end LibEsymRevL

#print axioms LibEsymRevL.esym_nil_zero
#print axioms LibEsymRevL.swap2
#print axioms LibEsymRevL.esym_snoc
#print axioms LibEsymRevL.esym_rv
