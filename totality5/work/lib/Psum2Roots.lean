/-
  lib/Psum2Roots.lean — T46 shared library, cycle 419 (G90): 2×2 version — s_k = α^k + β^k.

  Field, α ≠ β roots of x² − t x + d:
    s_roots    s_k(t, d) = α^k + β^k     (Psum2.s: s_0 = 2, s_1 = t, s_{k+2} = t s_{k+1} − d s_k)
  (compare Psum2.tr_pow2 and RootPsum.tr_roots on the same 2×2 companion matrix (c₁ = −t, c₀ = d).
   Agreement of the power-sum definition of agent1 lang/SymNLocal.psum_eq with the recurrence definition.)
  Lean 4 core only, no axioms.
-/
import lib.RootPsum

namespace LibPsum2Roots
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion

variable {R : Type} (K : CRing R)

/-- **α ≠ β roots of x² − tx + d ⇒ s_k = α^k + β^k.** -/
theorem s_roots (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (t d α β : R) (hab : α ≠ β)
    (ha : K.add (K.add (K.mul α α) (K.neg (K.mul t α))) d = K.zero)
    (hb : K.add (K.add (K.mul β β) (K.neg (K.mul t β))) d = K.zero) (k : Nat) :
    LibPsum2.s K t d k = K.add (pw K α k) (pw K β k) := by
  let c : Nat → R := fun l => Nat.casesOn l d (fun _ => K.neg t)
  let r : Nat → R := fun i => Nat.casesOn i α (fun _ => β)
  have hroot : ∀ i, i < 1 + 1 → K.add (pw K (r i) (1 + 1)) (sum (toSemi K) (fun l => K.mul (c l) (pw K (r i) l)) (rng (1 + 1))) = K.zero := by
    intro i hi
    cases i with
    | zero =>
      show K.add (K.mul (K.mul K.one α) α) (K.add (K.mul d K.one) (K.add (K.mul (K.neg t) (K.mul K.one α)) K.zero)) = K.zero
      exact Eq.trans (by lib_ring) ha
    | succ i' =>
      cases i' with
      | zero =>
        show K.add (K.mul (K.mul K.one β) β) (K.add (K.mul d K.one) (K.add (K.mul (K.neg t) (K.mul K.one β)) K.zero)) = K.zero
        exact Eq.trans (by lib_ring) hb
      | succ i'' => exact absurd hi (fun h => Nat.not_lt_zero i'' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
  have hdist : ∀ i j, i < 1 + 1 → j < 1 + 1 → i ≠ j → r i ≠ r j := by
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j' => exact hab
    | succ i' =>
      cases j with
      | zero => exact fun e => hab e.symm
      | succ j' =>
        cases i' with
        | zero =>
          cases j' with
          | zero => exact absurd rfl hij
          | succ _ => exact absurd hj (fun h => Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
        | succ _ => exact absurd hi (fun h => Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
  have e1 := LibPsum2.tr_pow2 K c t d rfl rfl k
  have e2 := LibRootPsum.tr_roots K c 1 r hroot hK h10 hinv hdist k
  rw [← e1, e2]
  show K.add (pw K α k) (K.add (pw K β k) K.zero) = _
  lib_ring

end LibPsum2Roots

#print axioms LibPsum2Roots.s_roots
