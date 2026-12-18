/-
  lib/EsymPlethClosed.lean — T46 shared library: the closed form of Sym^2(Sym^n) on root lists, for every n:
    Sym^2(Sym^n) has the same elementary symmetric sums as Sym^(2n) + det^2 Sym^(2n-4) + det^4 Sym^(2n-8) + ...
    pl              the right side: pl 0 = Sym^0, pl 1 = Sym^2, pl (n+2) = Sym^(2n+4) ++ det^2 (pl n)
    pl_cg           pl (n+1) ++ det (pl n) ~ Clebsch-Gordan list of Sym^(n+1) tensor Sym^(n+1)
    ee_map          equal e_k is preserved by scaling both lists
    sym2_closed     e_k(Sym^2(Sym^n)) = e_k(pl n) for all k          (induction on n and cancellation)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymPleth
import lib.EsymCancel

namespace LibEsymPlethClosed
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibEsymPieri LibEsymProdAlg LibEsymPermCG LibEsymCGAll
  LibEsymSym2Alt2 LibEsymCancel

section
variable {V : Type} (K : CRing V)

theorem ee_map (c : V) {L L' : List V} (h : ee K L L') : ee K (L.map (K.mul c)) (L'.map (K.mul c)) := by
  intro k
  rw [LibTlatSymScale.esym_map_scale K c L k, LibTlatSymScale.esym_map_scale K c L' k, h k]

variable (al be : V)

/-- Sym^(2n) ++ det^2 Sym^(2n-4) ++ det^4 Sym^(2n-8) ++ ... -/
def pl : Nat → List V
  | 0 => rts K al be 0 0
  | 1 => rts K al be 2 0
  | n + 2 => rts K al be (n + n + 4) 0 ++ ((pl n).map (K.mul (K.mul al be))).map (K.mul (K.mul al be))

theorem pl_cg : ∀ n : Nat, List.Perm (pl K al be (n + 1) ++ (pl K al be n).map (K.mul (K.mul al be)))
    (cgl K al be 0 (n + 1))
  | 0 => perm_refl' _
  | n + 1 => by
    have ih := pl_cg n
    show List.Perm ((rts K al be (n + n + 4) 0 ++ ((pl K al be n).map (K.mul (K.mul al be))).map (K.mul (K.mul al be)))
        ++ (pl K al be (n + 1)).map (K.mul (K.mul al be)))
      (rts K al be (0 + (n + 1) + (n + 1) + 2) 0 ++ (cgl K al be 0 (n + 1)).map (K.mul (K.mul al be)))
    rw [rts_idx K al be (show 0 + (n + 1) + (n + 1) + 2 = n + n + 4 from by lib_nat), app_assoc']
    refine perm_app_left' _ ?_
    refine List.Perm.trans ?_ (perm_map' _ ih)
    rw [map_app']
    exact perm_app_comm' _ _

/-- **Sym^2(Sym^n) = Sym^(2n) + det^2 Sym^(2n-4) + ... on the roots, every coefficient.** -/
theorem sym2_closed : ∀ n : Nat, ee K (sym2L K (rts K al be n 0)) (pl K al be n)
  | 0 => by
    show ee K [K.mul (LibTlatUpPow.pw K be 0) (LibTlatUpPow.pw K be 0)] [LibTlatUpPow.pw K be 0]
    rw [show K.mul (LibTlatUpPow.pw K be 0) (LibTlatUpPow.pw K be 0) = LibTlatUpPow.pw K be 0 from by
      show K.mul K.one K.one = K.one; lib_ring]
    exact ee_refl K _
  | n + 1 => by
    have h1 := LibSymPerm.esym_perm K (LibEsymPleth.sym2_rts K al be n)
    have h2 := LibSymPerm.esym_perm K (pl_cg K al be n)
    have h3 : ee K (sym2L K (rts K al be (n + 1) 0) ++ (pl K al be n).map (K.mul (K.mul al be)))
        (pl K al be (n + 1) ++ (pl K al be n).map (K.mul (K.mul al be))) :=
      ee_trans K (ee_app_left K _ (ee_map K _ (fun k => (sym2_closed n k).symm)))
        (ee_trans K h1 (fun k => (h2 k).symm))
    exact ee_cancel_right K _ _ _ h3
end

end LibEsymPlethClosed

#print axioms LibEsymPlethClosed.ee_map
#print axioms LibEsymPlethClosed.pl_cg
#print axioms LibEsymPlethClosed.sym2_closed
