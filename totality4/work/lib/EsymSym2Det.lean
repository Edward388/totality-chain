/-
  lib/EsymSym2Det.lean — T46 shared library: at the level of root lists, the tensor square of a degree-2 parameter
  is Sym^2 plus the determinant: the list of lib/TlatRSRoots with both parameters equal has the same elementary
  symmetric sums as the Sym^2 root list of lib/TlatSymEsym with one more root al be.
    rts2_val      rts al be 2 0 as an explicit list
    sym2_det_all  for every k:  e_k(rsl al be al be) = e_k(rts al be 2 0 ++ [al be])
  The two lists are permutations of each other; the proof checks every k, the cases k > 4 by
  lib/TlatSymEsym.esym_zero_above (both lists have length 4).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymTensorTop

namespace LibEsymSym2Det
open DetChain LibRing LibNewton LibTlatSymEsym LibTlatRSRoots

section
variable {V : Type} (K : CRing V)
variable (al be : V)

theorem rts2_val : rts K al be 2 0
    = [K.mul (LibTlatUpPow.pw K al 2) (LibTlatUpPow.pw K be 0),
       K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be 1),
       LibTlatUpPow.pw K be 2] := rfl

/-- The same list with every power opened. -/
theorem rts2_val' : rts K al be 2 0 = [K.mul al al, K.mul al be, K.mul be be] := by
  rw [rts2_val K al be,
    show K.mul (LibTlatUpPow.pw K al 2) (LibTlatUpPow.pw K be 0) = K.mul al al from by
      show K.mul (K.mul (K.mul K.one al) al) K.one = _; lib_ring,
    show K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be 1) = K.mul al be from by
      show K.mul (K.mul K.one al) (K.mul K.one be) = _; lib_ring,
    show LibTlatUpPow.pw K be 2 = K.mul be be from by
      show K.mul (K.mul K.one be) be = _; lib_ring]

/-- The Sym^2 list with the extra root, fully opened. -/
theorem rts2app : rts K al be 2 0 ++ [K.mul al be]
    = [K.mul al al, K.mul al be, K.mul be be, K.mul al be] := by
  rw [rts2_val' K al be]
  rfl

/-- **The tensor square is Sym^2 plus det, coefficient by coefficient.** -/
theorem sym2_det_all : ∀ k : Nat,
    esym K (rsl K al be al be) k = esym K (rts K al be 2 0 ++ [K.mul al be]) k
  | 0 => rfl
  | 1 => by
    rw [rts2app K al be]
    simp only [rsl, cons_succ, cons_zero, nil_zero, nil_succ]
    lib_ring
  | 2 => by
    rw [rts2app K al be]
    simp only [rsl, cons_succ, cons_zero, nil_zero, nil_succ]
    lib_ring
  | 3 => by
    rw [rts2app K al be]
    simp only [rsl, cons_succ, cons_zero, nil_zero, nil_succ]
    lib_ring
  | 4 => by
    rw [rts2app K al be]
    simp only [rsl, cons_succ, nil_zero, nil_succ]
    lib_ring
  | k + 5 => by
    have h1 := esym_zero_above K (rsl K al be al be) k
    have h2 := esym_zero_above K (rts K al be 2 0 ++ [K.mul al be]) k
    rw [show k + 5 = 4 + 1 + k from by lib_nat]
    rw [show esym K (rsl K al be al be) (4 + 1 + k) = K.zero from h1,
      show esym K (rts K al be 2 0 ++ [K.mul al be]) (4 + 1 + k) = K.zero from h2]
end

end LibEsymSym2Det

#print axioms LibEsymSym2Det.rts2_val
#print axioms LibEsymSym2Det.sym2_det_all

#print axioms LibEsymSym2Det.rts2_val'
#print axioms LibEsymSym2Det.rts2app
