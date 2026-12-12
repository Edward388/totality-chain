/-
  lib/GridSym8.lean — T46 shared library (G1374k piece): the 8-fold symmetry of a square grid sum and a Bool indicator.

    ind            ind K b = 1 if b, 0 otherwise (used as ind K (decide p): values by decide_eq_true / decide_eq_false, no if)
    ind_true/false
    gs_sym8_zero   F symmetric (F_(M−i) = F_i) and the sum of c over the 8 images of (i,j) under i ↦ M−i, j ↦ M−j, (i,j) ↦ (j,i)
                   is 0 pointwise  ⇒  8 · Σ_(i,j ≤ M) c(i,j) F_i F_j = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GridSym

namespace LibGridSym8
open DetChain LibRing LibSum LibSemi LibGridSym

variable {R : Type} (K : CRing R)

def ind : Bool → R
  | true => K.one
  | false => K.zero

theorem ind_true : ind K true = K.one := rfl
theorem ind_false : ind K false = K.zero := rfl

theorem gs_sym8_zero (c : Nat → Nat → R) (F : Nat → R) (M : Nat) (hF : ∀ i, i ≤ M → F (M - i) = F i)
    (h : ∀ i j, i ≤ M → j ≤ M →
      K.add (K.add (K.add (c i j) (c (M - i) j)) (K.add (c i (M - j)) (c (M - i) (M - j))))
            (K.add (K.add (c j i) (c j (M - i))) (K.add (c (M - j) i) (c (M - j) (M - i)))) = K.zero) :
    K.mul (castN K 8) (gs K c F F M M) = K.zero := by
  -- the transposed coefficient has the same grid sum
  let ct : Nat → Nat → R := fun i j => c j i
  have et : gs K c F F M M = gs K ct F F M M := gs_swap K c F M
  let s4 : (Nat → Nat → R) → Nat → Nat → R := fun d i j => K.add (K.add (d i j) (d (M - i) j)) (K.add (d i (M - j)) (d (M - i) (M - j)))
  have four : ∀ d : Nat → Nat → R, gs K (s4 d) F F M M = K.mul (castN K 4) (gs K d F F M M) := by
    intro d
    show gs K (fun i j => K.add (K.add (d i j) (d (M - i) j)) (K.add (d i (M - j)) (d (M - i) (M - j)))) F F M M = _
    rw [gs_add, gs_add, gs_add]
    rw [← gs_refl_left K d F F M M hF, ← gs_refl_right K d F F M M hF,
      ← gs_refl_right K (fun i j => d (M - i) j) F F M M hF, ← gs_refl_left K d F F M M hF]
    rw [show castN K 4 = K.add (K.add K.one K.one) (K.add K.one K.one) by lib_ring]; lib_ring
  have z := gs_zero K (fun i j => K.add (s4 c i j) (s4 ct i j)) F F M M h
  rw [gs_add, four c, four ct, ← et] at z
  rw [show castN K 8 = K.add (castN K 4) (castN K 4) by lib_ring, ← z]; lib_ring

end LibGridSym8

#print axioms LibGridSym8.ind_true
#print axioms LibGridSym8.gs_sym8_zero
#print axioms LibGridSym8.ind_false
