/-
  lib/EsymPleth.lean — T46 shared library: plethysm of Sym^n at the level of root lists, for every n.
    alt2_rts      Lambda^2(Sym^(n+1)) ~ det · Sym^2(Sym^n)             (a permutation)
    sym2_rts      Sym^2(Sym^(n+1)) ++ det · Sym^2(Sym^n) ~ Clebsch-Gordan list of Sym^(n+1) tensor Sym^(n+1)
    sym2_rts_all  the same for every elementary symmetric sum
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSqTrace
import lib.EsymCGComm

namespace LibEsymPleth
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibEsymProdAlg LibEsymPermCG LibEsymCGAll LibEsymCGStep
  LibEsymSym2Alt2 LibEsymSqTrace

section
variable {V : Type} (K : CRing V)
variable (al be : V)

/-- **Lambda^2(Sym^(n+1)) = det Sym^2(Sym^n) on the roots.** -/
theorem alt2_rts : ∀ n : Nat,
    List.Perm (alt2L K (rts K al be (n + 1) 0)) ((sym2L K (rts K al be n 0)).map (K.mul (K.mul al be)))
  | 0 => by
    show List.Perm [K.mul (K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be 0)) (LibTlatUpPow.pw K be 1)]
      [K.mul (K.mul al be) (K.mul (LibTlatUpPow.pw K be 0) (LibTlatUpPow.pw K be 0))]
    rw [show K.mul (K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be 0)) (LibTlatUpPow.pw K be 1)
        = K.mul (K.mul al be) (K.mul (LibTlatUpPow.pw K be 0) (LibTlatUpPow.pw K be 0)) from by
      show K.mul (K.mul (K.mul K.one al) K.one) (K.mul K.one be) = K.mul (K.mul al be) (K.mul K.one K.one); lib_ring]
  | n + 1 => by
    have ih := alt2_rts n
    -- unfold one step on both sides
    rw [rts_succ_split K al be (n + 1), rts_succ_split K al be n]
    show List.Perm
      ((K.mul be (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0))
          :: ((rts K al be n 0).map (K.mul be)).map (K.mul be)).map
          (K.mul (K.mul (LibTlatUpPow.pw K al (n + 1 + 1)) (LibTlatUpPow.pw K be 0)))
        ++ alt2L K ((K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0)
          :: (rts K al be n 0).map (K.mul be)).map (K.mul be)))
      ((K.mul (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0))
            (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0))
          :: (((rts K al be n 0).map (K.mul be)).map (K.mul (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0)))
            ++ sym2L K ((rts K al be n 0).map (K.mul be)))).map (K.mul (K.mul al be)))
    rw [alt2_map K be, sym2_map K be]
    show List.Perm
      (K.mul (K.mul (LibTlatUpPow.pw K al (n + 1 + 1)) (LibTlatUpPow.pw K be 0))
          (K.mul be (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0)))
        :: (((rts K al be n 0).map (K.mul be)).map (K.mul be)).map
          (K.mul (K.mul (LibTlatUpPow.pw K al (n + 1 + 1)) (LibTlatUpPow.pw K be 0)))
        ++ (alt2L K (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0)
          :: (rts K al be n 0).map (K.mul be))).map (K.mul (K.mul be be)))
      (K.mul (K.mul al be) (K.mul (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0))
            (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0)))
        :: ((((rts K al be n 0).map (K.mul be)).map (K.mul (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0))))
          ++ (sym2L K (rts K al be n 0)).map (K.mul (K.mul be be))).map (K.mul (K.mul al be)))
    rw [map_app']
    have ih' : List.Perm ((alt2L K (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0)
          :: (rts K al be n 0).map (K.mul be))).map (K.mul (K.mul be be)))
        (((sym2L K (rts K al be n 0)).map (K.mul (K.mul al be))).map (K.mul (K.mul be be))) := by
      rw [← rts_succ_split K al be n]; exact perm_map' _ ih
    refine List.Perm.trans (perm_app_left' _ ih') ?_
    -- the head entries and the middle blocks agree as values
    have hhead : K.mul (K.mul (LibTlatUpPow.pw K al (n + 1 + 1)) (LibTlatUpPow.pw K be 0))
        (K.mul be (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0)))
        = K.mul (K.mul al be) (K.mul (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0))
            (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0))) := by
      show K.mul (K.mul (K.mul (LibTlatUpPow.pw K al (n + 1)) al) _) _ = _; lib_ring
    have hmid : (((rts K al be n 0).map (K.mul be)).map (K.mul be)).map
          (K.mul (K.mul (LibTlatUpPow.pw K al (n + 1 + 1)) (LibTlatUpPow.pw K be 0)))
        = (((rts K al be n 0).map (K.mul be)).map
          (K.mul (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0)))).map (K.mul (K.mul al be)) := by
      rw [← map_mul_mul K, ← map_mul_mul K, ← map_mul_mul K, ← map_mul_mul K,
        map_c K (show K.mul (K.mul (K.mul (LibTlatUpPow.pw K al (n + 1 + 1)) (LibTlatUpPow.pw K be 0)) be) be
          = K.mul (K.mul (K.mul al be) (K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0))) be from by
          show K.mul (K.mul (K.mul (K.mul (LibTlatUpPow.pw K al (n + 1)) al) _) be) be = _; lib_ring)]
    have htail : ((sym2L K (rts K al be n 0)).map (K.mul (K.mul al be))).map (K.mul (K.mul be be))
        = ((sym2L K (rts K al be n 0)).map (K.mul (K.mul be be))).map (K.mul (K.mul al be)) := by
      rw [← map_mul_mul K, ← map_mul_mul K,
        map_c K (show K.mul (K.mul be be) (K.mul al be) = K.mul (K.mul al be) (K.mul be be) from by lib_ring)]
    rw [hhead, hmid, htail]
    exact perm_refl' _

/-- **Sym^2(Sym^(n+1)) and det Sym^2(Sym^n) together are the Clebsch-Gordan list of the tensor square.** -/
theorem sym2_rts (n : Nat) :
    List.Perm (sym2L K (rts K al be (n + 1) 0) ++ (sym2L K (rts K al be n 0)).map (K.mul (K.mul al be)))
      (cgl K al be 0 (n + 1)) :=
  List.Perm.trans (perm_app_left' _ (List.Perm.symm (alt2_rts K al be n)))
    (List.Perm.trans (List.Perm.symm (tensor_sq K _)) (LibEsymCGComm.cg_square K al be (n + 1)))

theorem sym2_rts_all (n k : Nat) :
    esym K (sym2L K (rts K al be (n + 1) 0) ++ (sym2L K (rts K al be n 0)).map (K.mul (K.mul al be))) k
      = esym K (cgl K al be 0 (n + 1)) k :=
  LibSymPerm.esym_perm K (sym2_rts K al be n) k
end

end LibEsymPleth

#print axioms LibEsymPleth.alt2_rts
#print axioms LibEsymPleth.sym2_rts
#print axioms LibEsymPleth.sym2_rts_all
