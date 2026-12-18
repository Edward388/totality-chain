/-
  lib/EsymAltKGL2.lean — T46 shared library: exterior powers for twists and for GL2 Satake parameters.
    map_mul_r      L scaled on the right by y equals L scaled on the left by y (entry by entry)
    altk_twist     Lambda^k (L ⊗ [y]) = y^k · Lambda^k L          (twist by a character)
    altk_gl2_one, altk_gl2_two, altk_gl2_big   Lambda^k [al, be] for k = 1, 2, >= 3
    altk_sym_top   Lambda^(n+1) (Sym^n [al, be]) = [(al be)^tri(n)]   (central character of Sym^n)
    altk_sym2_alt  Lambda^2 (Sym^2 [al, be]) ~ al be · Sym^2 [al, be]  (adjoint twisted by det)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKDet
import lib.EsymGL2x2Sq

namespace LibEsymAltKGL2
open DetChain LibRing LibEsymProdL LibEsymSym2Alt2 LibEsymAltK LibEsymSymDet LibTlatSymEsym

section
variable {V : Type} (K : CRing V)

theorem map_mul_r (y : V) : ∀ L : List V, L.map (fun x => K.mul x y) = L.map (K.mul y)
  | [] => rfl
  | x :: L => by
    show K.mul x y :: L.map (fun x => K.mul x y) = K.mul y x :: L.map (K.mul y)
    rw [map_mul_r y L, show K.mul x y = K.mul y x from by lib_ring]

/-- **Twisting by a character scales Lambda^k by y^k.** -/
theorem altk_twist (y : V) (L : List V) (k : Nat) :
    altk K (prodList K L [y]) k = (altk K L k).map (K.mul (LibTlatUpPow.pw K y k)) := by
  rw [LibEsymGL2x2Sq.prod_single_r, map_mul_r, altk_map]

theorem altk_gl2_one (al be : V) : altk K [al, be] 1 = [K.mul al K.one, K.mul be K.one] := rfl

theorem altk_gl2_two (al be : V) : altk K [al, be] 2 = [K.mul al (K.mul be K.one)] := rfl

theorem altk_gl2_big (al be : V) (j : Nat) : altk K [al, be] (j + 3) = [] := by
  have h := altk_big K [al, be] j
  rw [show ln [al, be] + j + 1 = j + 3 from by show 0 + 1 + 1 + j + 1 = j + 3; lib_nat] at h
  exact h

variable (al be : V)

/-- **The top exterior power of Sym^n is the central character (al be)^(n(n+1)/2).** -/
theorem altk_sym_top (n : Nat) :
    altk K (rts K al be n 0) (n + 1) = [LibTlatUpPow.pw K (K.mul al be) (tri n)] := by
  have h := altk_top K (rts K al be n 0)
  rw [ln_rts, prd_rts] at h
  exact h

/-- **Lambda^2 of Sym^2 is the adjoint twisted by the determinant.** -/
theorem altk_sym2_alt : List.Perm (altk K (rts K al be 2 0) 2) ((rts K al be 2 0).map (K.mul (K.mul al be))) := by
  rw [← alt2_sym2 K al be]
  exact altk_two K _
end

end LibEsymAltKGL2

#print axioms LibEsymAltKGL2.map_mul_r
#print axioms LibEsymAltKGL2.altk_twist
#print axioms LibEsymAltKGL2.altk_gl2_one
#print axioms LibEsymAltKGL2.altk_gl2_two
#print axioms LibEsymAltKGL2.altk_gl2_big
#print axioms LibEsymAltKGL2.altk_sym_top
#print axioms LibEsymAltKGL2.altk_sym2_alt
