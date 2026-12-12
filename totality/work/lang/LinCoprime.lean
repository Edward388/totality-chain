/-
  lang/LinCoprime — two coprimality tools for the linear-gcd step of the primitive element (TowerExists step T4):
    euclid        in any commutative ring: a p + b q = 1 and q s = p t  ⇒  s = p (s a + b t)   (p divides s)
    one_elt       a list of length 1 is a singleton
    lin_coprime   over a field (lang/ResEuclid.FieldT): d(e) ≠ 0  ⇒  ∃ a b, a d + b (x − e) = 1
                  (divide d by the monic x − e with lang/MonicDiv; the remainder is the constant d(e))
  Lean 4 core plus lang/MonicDiv, lang/NewtonSplit; proofs by hand (lib_ring), no axioms.
-/
import lang.MonicDiv
import lang.NewtonSplit

namespace LinCoprime

open DetChain LibRing
open LibPoly (ev)
open Found.Mot60 (ZTest PolT mk polRing mk_eq)
open HenselDeg (mk_add mk_mul)
open ResEuclid (FieldT)

/-- **Euclid's lemma from a Bezout relation**. -/
theorem euclid {S : Type} (P : CRing S) (a b p q s t : S) (hB : P.add (P.mul a p) (P.mul b q) = P.one)
    (h : P.mul q s = P.mul p t) : s = P.mul p (P.add (P.mul s a) (P.mul b t)) := by
  calc s = P.mul s (P.add (P.mul a p) (P.mul b q)) := by rw [hB]; lib_ring
    _ = P.add (P.mul p (P.mul s a)) (P.mul b (P.mul q s)) := by lib_ring
    _ = _ := by rw [h]; lib_ring

/-- A (Q G + C) + (−(A Q)) G = A C. -/
theorem alg_lc {S : Type} (P : CRing S) (A Q G C : S) :
    P.add (P.mul A (P.add (P.mul Q G) C)) (P.mul (P.neg (P.mul A Q)) G) = P.mul A C := by
  lib_ring

/-- a list of length 1 is a singleton. -/
theorem one_elt {α : Type} : ∀ l : List α, l.length = 1 → Exists fun a => l = [a]
  | [], h => Nat.noConfusion h
  | [a], _ => ⟨a, rfl⟩
  | _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)

section
variable {R : Type} (K : CRing R) (F : FieldT K)

/-- **a polynomial not vanishing at e is coprime to x − e**. -/
theorem lin_coprime (e : R) (p : List R) (h : F.Z.isZ (ev K p e) = false) :
    Exists fun a : PolT K F.Z => Exists fun b : PolT K F.Z =>
      (polRing K F.Z).add ((polRing K F.Z).mul a (mk K F.Z p)) ((polRing K F.Z).mul b (mk K F.Z [K.neg e, K.one]))
        = (polRing K F.Z).one :=
  match one_elt _ (MonicDiv.divM_len K [K.neg e] p) with
  | ⟨r0, hr⟩ => by
    have hp : mk K F.Z p = (polRing K F.Z).add ((polRing K F.Z).mul (mk K F.Z (MonicDiv.divM K [K.neg e] p).1)
        (mk K F.Z ([K.neg e] ++ [K.one]))) (mk K F.Z [r0]) := by
      rw [← hr, ← mk_mul, ← mk_add]
      exact mk_eq K F.Z _ _ (MonicDiv.divM_ext K [K.neg e] p)
    have hr0 : ev K p e = r0 := by
      rw [MonicDiv.divM_spec K [K.neg e] e p, hr]
      show K.add (K.mul (ev K (MonicDiv.divM K [K.neg e] p).1 e)
          (K.add (K.neg e) (K.mul e (K.add K.one (K.mul e K.zero))))) (K.add r0 (K.mul e K.zero)) = r0
      lib_ring
    rw [hr0] at h
    refine ⟨mk K F.Z [F.inv r0],
      (polRing K F.Z).neg ((polRing K F.Z).mul (mk K F.Z [F.inv r0]) (mk K F.Z (MonicDiv.divM K [K.neg e] p).1)), ?_⟩
    rw [hp]
    refine (alg_lc (polRing K F.Z) _ _ _ _).trans ?_
    rw [NewtonSplit.C_mul K F.Z, F.inv_mul r0 h]
    rfl

end

end LinCoprime

#print axioms LinCoprime.euclid
#print axioms LinCoprime.alg_lc
#print axioms LinCoprime.one_elt
#print axioms LinCoprime.lin_coprime
