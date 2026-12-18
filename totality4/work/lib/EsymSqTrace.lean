/-
  lib/EsymSqTrace.lean — T46 shared library: traces of the symmetric and exterior squares of a root list.
    sqL             the squares x_i^2
    sym2_split      sym2L L ~ sqL L ++ alt2L L
    sym2_trace      e_1(Sym^2 L) = e_1(sqL L) + e_1(Lambda^2 L)
    sq_trace        e_1(L)^2 = e_1(sqL L) + 2 e_1(Lambda^2 L)      (no division)
    sym2_map, alt2_map   scaling L by c scales Sym^2 and Lambda^2 by c^2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSym2Alt2

namespace LibEsymSqTrace
open DetChain LibRing LibNewton LibEsymProdL LibEsymProdAlg LibEsymPermCG LibEsymSym2Alt2

section
variable {V : Type} (K : CRing V)

def sqL : List V → List V
  | [] => []
  | x :: L => K.mul x x :: sqL L

theorem sym2_split : ∀ L : List V, List.Perm (sym2L K L) (sqL K L ++ alt2L K L)
  | [] => List.Perm.nil
  | x :: L => by
    show List.Perm (K.mul x x :: (L.map (K.mul x) ++ sym2L K L)) (K.mul x x :: (sqL K L ++ (L.map (K.mul x) ++ alt2L K L)))
    refine List.Perm.cons _ ?_
    refine List.Perm.trans (perm_app_left' _ (sym2_split L)) ?_
    rw [← app_assoc', ← app_assoc']
    exact perm_app_right' _ (perm_app_comm' _ _)

theorem sym2_trace (L : List V) :
    esym K (sym2L K L) 1 = K.add (esym K (sqL K L) 1) (esym K (alt2L K L) 1) := by
  rw [LibSymPerm.esym_perm K (sym2_split K L) 1, esym1_app]

/-- **e_1(L)^2 = Σ x_i^2 + 2 Σ_{i<j} x_i x_j.** -/
theorem sq_trace (L : List V) :
    K.mul (esym K L 1) (esym K L 1) = K.add (esym K (sqL K L) 1) (K.add (esym K (alt2L K L) 1) (esym K (alt2L K L) 1)) := by
  rw [← esym1_prod, LibSymPerm.esym_perm K (tensor_sq K L) 1, esym1_app, sym2_trace K L]
  lib_ring

theorem sym2_map (c : V) : ∀ L : List V, sym2L K (L.map (K.mul c)) = (sym2L K L).map (K.mul (K.mul c c))
  | [] => rfl
  | x :: L => by
    show K.mul (K.mul c x) (K.mul c x) :: ((L.map (K.mul c)).map (K.mul (K.mul c x)) ++ sym2L K (L.map (K.mul c)))
      = K.mul (K.mul c c) (K.mul x x) :: ((L.map (K.mul x)) ++ sym2L K L).map (K.mul (K.mul c c))
    rw [sym2_map c L, map_app', ← map_mul_mul K, ← map_mul_mul K,
      LibEsymCGAll.map_c K (show K.mul (K.mul c x) c = K.mul (K.mul c c) x from by lib_ring),
      show K.mul (K.mul c x) (K.mul c x) = K.mul (K.mul c c) (K.mul x x) from by lib_ring]

theorem alt2_map (c : V) : ∀ L : List V, alt2L K (L.map (K.mul c)) = (alt2L K L).map (K.mul (K.mul c c))
  | [] => rfl
  | x :: L => by
    show (L.map (K.mul c)).map (K.mul (K.mul c x)) ++ alt2L K (L.map (K.mul c))
      = ((L.map (K.mul x)) ++ alt2L K L).map (K.mul (K.mul c c))
    rw [alt2_map c L, map_app', ← map_mul_mul K, ← map_mul_mul K,
      LibEsymCGAll.map_c K (show K.mul (K.mul c x) c = K.mul (K.mul c c) x from by lib_ring)]
end

end LibEsymSqTrace

#print axioms LibEsymSqTrace.sym2_split
#print axioms LibEsymSqTrace.sym2_trace
#print axioms LibEsymSqTrace.sq_trace
#print axioms LibEsymSqTrace.sym2_map
#print axioms LibEsymSqTrace.alt2_map
