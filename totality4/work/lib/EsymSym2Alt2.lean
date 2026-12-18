/-
  lib/EsymSym2Alt2.lean — T46 shared library: the symmetric and exterior squares of a root list, and the
  plethysm checks Sym^2(Sym^2) = Sym^4 + det^2 and Lambda^2(Sym^2) = det Sym^2 at the level of root lists.
    sym2L, alt2L     x_i x_j for i ≤ j, and for i < j
    tensor_sq        prodList L L ~ sym2L L ++ alt2L L          (tensor square = Sym^2 + Lambda^2)
    rts4_val         the Sym^4 root list with the powers opened
    sym2_sym2        sym2L (Sym^2) ~ Sym^4 ++ [det^2]
    alt2_sym2        alt2L (Sym^2) = det · Sym^2               (entry by entry)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymCGAll

namespace LibEsymSym2Alt2
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibEsymProdAlg LibEsymPermCG LibEsymCGAll

section
variable {V : Type} (K : CRing V)

/-- Roots of the symmetric square: x_i x_j, i ≤ j. -/
def sym2L : List V → List V
  | [] => []
  | x :: L => K.mul x x :: (L.map (K.mul x) ++ sym2L L)

/-- Roots of the exterior square: x_i x_j, i < j. -/
def alt2L : List V → List V
  | [] => []
  | x :: L => L.map (K.mul x) ++ alt2L L

/-- **Tensor square = symmetric square + exterior square (as root lists).** -/
theorem tensor_sq : ∀ L : List V, List.Perm (prodList K L L) (sym2L K L ++ alt2L K L)
  | [] => List.Perm.nil
  | x :: L => by
    show List.Perm (K.mul x x :: (L.map (K.mul x) ++ prodList K L (x :: L)))
      (K.mul x x :: (L.map (K.mul x) ++ sym2L K L) ++ (L.map (K.mul x) ++ alt2L K L))
    refine List.Perm.cons _ ?_
    refine List.Perm.trans (perm_app_left' _ (prod_cons_right K x L L)) ?_
    refine List.Perm.trans (perm_app_left' _ (perm_app_left' _ (tensor_sq L))) ?_
    -- Lx ++ (Lx ++ (S ++ A))  ~  (Lx ++ S) ++ (Lx ++ A)
    show List.Perm (L.map (K.mul x) ++ (L.map (K.mul x) ++ (sym2L K L ++ alt2L K L)))
      ((L.map (K.mul x) ++ sym2L K L) ++ (L.map (K.mul x) ++ alt2L K L))
    rw [app_assoc' (L.map (K.mul x)) (sym2L K L)]
    refine perm_app_left' _ ?_
    rw [← app_assoc', ← app_assoc' (sym2L K L)]
    exact perm_app_right' _ (perm_app_comm' _ _)

variable (al be : V)

theorem rts4_val : rts K al be 4 0
    = [K.mul (K.mul al al) (K.mul al al), K.mul (K.mul al al) (K.mul al be), K.mul (K.mul al al) (K.mul be be),
       K.mul (K.mul al be) (K.mul be be), K.mul (K.mul be be) (K.mul be be)] := by
  show [K.mul (LibTlatUpPow.pw K al 4) (LibTlatUpPow.pw K be 0), K.mul (LibTlatUpPow.pw K al 3) (LibTlatUpPow.pw K be 1),
        K.mul (LibTlatUpPow.pw K al 2) (LibTlatUpPow.pw K be 2), K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be 3),
        LibTlatUpPow.pw K be 4] = _
  rw [show K.mul (LibTlatUpPow.pw K al 4) (LibTlatUpPow.pw K be 0) = K.mul (K.mul al al) (K.mul al al) from by
      show K.mul (K.mul (K.mul (K.mul (K.mul K.one al) al) al) al) K.one = _; lib_ring,
    show K.mul (LibTlatUpPow.pw K al 3) (LibTlatUpPow.pw K be 1) = K.mul (K.mul al al) (K.mul al be) from by
      show K.mul (K.mul (K.mul (K.mul K.one al) al) al) (K.mul K.one be) = _; lib_ring,
    show K.mul (LibTlatUpPow.pw K al 2) (LibTlatUpPow.pw K be 2) = K.mul (K.mul al al) (K.mul be be) from by
      show K.mul (K.mul (K.mul K.one al) al) (K.mul (K.mul K.one be) be) = _; lib_ring,
    show K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be 3) = K.mul (K.mul al be) (K.mul be be) from by
      show K.mul (K.mul K.one al) (K.mul (K.mul (K.mul K.one be) be) be) = _; lib_ring,
    show LibTlatUpPow.pw K be 4 = K.mul (K.mul be be) (K.mul be be) from by
      show K.mul (K.mul (K.mul (K.mul K.one be) be) be) be = _; lib_ring]

/-- **Sym^2(Sym^2) = Sym^4 + det^2 on the roots.** -/
theorem sym2_sym2 : List.Perm (sym2L K (rts K al be 2 0)) (rts K al be 4 0 ++ [K.mul (K.mul al be) (K.mul al be)]) := by
  rw [LibEsymSym2Det.rts2_val' K al be, rts4_val K al be]
  show List.Perm
    [K.mul (K.mul al al) (K.mul al al), K.mul (K.mul al al) (K.mul al be), K.mul (K.mul al al) (K.mul be be),
     K.mul (K.mul al be) (K.mul al be), K.mul (K.mul al be) (K.mul be be), K.mul (K.mul be be) (K.mul be be)]
    [K.mul (K.mul al al) (K.mul al al), K.mul (K.mul al al) (K.mul al be), K.mul (K.mul al al) (K.mul be be),
     K.mul (K.mul al be) (K.mul be be), K.mul (K.mul be be) (K.mul be be), K.mul (K.mul al be) (K.mul al be)]
  refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))
  exact perm_middle' _ [] [K.mul (K.mul al be) (K.mul be be), K.mul (K.mul be be) (K.mul be be)]

/-- **Lambda^2(Sym^2) = det Sym^2 on the roots.** -/
theorem alt2_sym2 : alt2L K (rts K al be 2 0) = (rts K al be 2 0).map (K.mul (K.mul al be)) := by
  rw [LibEsymSym2Det.rts2_val' K al be]
  show [K.mul (K.mul al al) (K.mul al be), K.mul (K.mul al al) (K.mul be be), K.mul (K.mul al be) (K.mul be be)]
    = [K.mul (K.mul al be) (K.mul al al), K.mul (K.mul al be) (K.mul al be), K.mul (K.mul al be) (K.mul be be)]
  rw [show K.mul (K.mul al al) (K.mul al be) = K.mul (K.mul al be) (K.mul al al) from by lib_ring,
    show K.mul (K.mul al al) (K.mul be be) = K.mul (K.mul al be) (K.mul al be) from by lib_ring]
end

end LibEsymSym2Alt2

#print axioms LibEsymSym2Alt2.tensor_sq
#print axioms LibEsymSym2Alt2.rts4_val
#print axioms LibEsymSym2Alt2.sym2_sym2
#print axioms LibEsymSym2Alt2.alt2_sym2
