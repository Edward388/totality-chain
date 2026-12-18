/-
  lib/EsymSym2Std.lean — T46 shared library: at the level of root lists, Sym^2 tensor std is Sym^3 plus std twisted
  by the determinant (the list form of lib/TlatSymDec.sym2_std).
    rts1_val, rts3_val   the Sym^1 and Sym^3 root lists with the powers opened
    sym2_std_all         for every k: e_k(prodList (rts 2) (rts 1)) = e_k(rts 3 ++ (rts 1 scaled by al be))
  Both lists have six entries; the cases k > 6 vanish by lib/TlatSymEsym.esym_zero_above.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSym2Det

namespace LibEsymSym2Std
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibTlatRSRoots

section
variable {V : Type} (K : CRing V)
variable (al be : V)

theorem rts1_val : rts K al be 1 0 = [al, be] := by
  show [K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be 0), LibTlatUpPow.pw K be 1] = _
  rw [show K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be 0) = al from by
      show K.mul (K.mul K.one al) K.one = _; lib_ring,
    show LibTlatUpPow.pw K be 1 = be from by show K.mul K.one be = _; lib_ring]

theorem rts3_val : rts K al be 3 0
    = [K.mul (K.mul al al) al, K.mul (K.mul al al) be, K.mul (K.mul al be) be,
       K.mul (K.mul be be) be] := by
  show [K.mul (LibTlatUpPow.pw K al 3) (LibTlatUpPow.pw K be 0),
        K.mul (LibTlatUpPow.pw K al 2) (LibTlatUpPow.pw K be 1),
        K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be 2),
        LibTlatUpPow.pw K be 3] = _
  rw [show K.mul (LibTlatUpPow.pw K al 3) (LibTlatUpPow.pw K be 0) = K.mul (K.mul al al) al from by
      show K.mul (K.mul (K.mul (K.mul K.one al) al) al) K.one = _; lib_ring,
    show K.mul (LibTlatUpPow.pw K al 2) (LibTlatUpPow.pw K be 1) = K.mul (K.mul al al) be from by
      show K.mul (K.mul (K.mul K.one al) al) (K.mul K.one be) = _; lib_ring,
    show K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be 2) = K.mul (K.mul al be) be from by
      show K.mul (K.mul K.one al) (K.mul (K.mul K.one be) be) = _; lib_ring,
    show LibTlatUpPow.pw K be 3 = K.mul (K.mul be be) be from by
      show K.mul (K.mul (K.mul K.one be) be) be = _; lib_ring]

/-- The product list, written out. -/
theorem hL : prodList K [K.mul al al, K.mul al be, K.mul be be] [al, be]
    = [K.mul (K.mul al al) al, K.mul (K.mul al al) be, K.mul (K.mul al be) al, K.mul (K.mul al be) be,
       K.mul (K.mul be be) al, K.mul (K.mul be be) be] := rfl

/-- The direct sum, written out. -/
theorem hR : ([K.mul (K.mul al al) al, K.mul (K.mul al al) be, K.mul (K.mul al be) be,
      K.mul (K.mul be be) be] : List V) ++ ([al, be].map (K.mul (K.mul al be)))
    = [K.mul (K.mul al al) al, K.mul (K.mul al al) be, K.mul (K.mul al be) be, K.mul (K.mul be be) be,
       K.mul (K.mul al be) al, K.mul (K.mul al be) be] := rfl

/-- **Sym^2 tensor std equals Sym^3 plus std twisted by det, coefficient by coefficient.** -/
theorem sym2_std_all : ∀ k : Nat,
    esym K (prodList K (rts K al be 2 0) (rts K al be 1 0)) k
      = esym K (rts K al be 3 0 ++ (rts K al be 1 0).map (K.mul (K.mul al be))) k
  | 0 => by
    rw [LibEsymSym2Det.rts2_val' K al be, rts1_val K al be, rts3_val K al be, hL K al be, hR K al be]
    rfl
  | 1 => by
    rw [LibEsymSym2Det.rts2_val' K al be, rts1_val K al be, rts3_val K al be, hL K al be, hR K al be]
    simp only [cons_succ, cons_zero, nil_zero, nil_succ]
    lib_ring
  | 2 => by
    rw [LibEsymSym2Det.rts2_val' K al be, rts1_val K al be, rts3_val K al be, hL K al be, hR K al be]
    simp only [cons_succ, cons_zero, nil_zero, nil_succ]
    lib_ring
  | 3 => by
    rw [LibEsymSym2Det.rts2_val' K al be, rts1_val K al be, rts3_val K al be, hL K al be, hR K al be]
    simp only [cons_succ, cons_zero, nil_zero, nil_succ]
    lib_ring
  | 4 => by
    rw [LibEsymSym2Det.rts2_val' K al be, rts1_val K al be, rts3_val K al be, hL K al be, hR K al be]
    simp only [cons_succ, cons_zero, nil_zero, nil_succ]
    lib_ring
  | 5 => by
    rw [LibEsymSym2Det.rts2_val' K al be, rts1_val K al be, rts3_val K al be, hL K al be, hR K al be]
    simp only [cons_succ, cons_zero, nil_zero, nil_succ]
    lib_ring
  | 6 => by
    rw [LibEsymSym2Det.rts2_val' K al be, rts1_val K al be, rts3_val K al be, hL K al be, hR K al be]
    simp only [cons_succ, cons_zero, nil_zero, nil_succ]
    lib_ring
  | k + 7 => by
    have h1 := esym_zero_above K (prodList K (rts K al be 2 0) (rts K al be 1 0)) k
    have h2 := esym_zero_above K (rts K al be 3 0 ++ (rts K al be 1 0).map (K.mul (K.mul al be))) k
    rw [show k + 7 = 6 + 1 + k from by lib_nat]
    rw [show esym K (prodList K (rts K al be 2 0) (rts K al be 1 0)) (6 + 1 + k) = K.zero from h1,
      show esym K (rts K al be 3 0 ++ (rts K al be 1 0).map (K.mul (K.mul al be))) (6 + 1 + k)
        = K.zero from h2]
end

end LibEsymSym2Std

#print axioms LibEsymSym2Std.rts1_val
#print axioms LibEsymSym2Std.rts3_val
#print axioms LibEsymSym2Std.hL
#print axioms LibEsymSym2Std.hR
#print axioms LibEsymSym2Std.sym2_std_all
