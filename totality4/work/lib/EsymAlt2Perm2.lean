/-
  lib/EsymAlt2Perm2.lean — T46 shared library: Lambda^2(Sym^(n+1)) is a permutation of det · pl n (the
  permutation strengthening of lib/EsymAlt2Closed.alt2_closed).
    rts_mid2     det · rts (2n+4) ~ [a^(n+3) b^(n+3)] ++ a^(n+3)·det·rts (n+1) ++ b^(n+3)·det·rts (n+1)
    alt2_perm    alt2L (rts (n+1) 0) ~ det · pl n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSym2Perm
import lib.EsymAlt2Perm

namespace LibEsymAlt2Perm2
open DetChain LibRing LibTlatSymEsym LibEsymSym2Alt2 LibEsymProdL LibEsymProdAlg LibEsymPermCG LibEsymCGAll
  LibEsymPlethClosed LibEsymSq2App LibEsymSqTrace LibEsymSymDet LibEsymSym2Perm

section
variable {V : Type} (K : CRing V) (a b : V)

theorem rts_mid2 (n : Nat) : List.Perm ((rts K a b (n + n + 4) 0).map (K.mul (K.mul a b)))
    (alt2L K [LibTlatUpPow.pw K a (n + 1 + 2), LibTlatUpPow.pw K b (n + 1 + 2)]
      ++ (((rts K a b (n + 1) 0).map (K.mul (K.mul a b))).map (K.mul (LibTlatUpPow.pw K a (n + 1 + 2)))
        ++ (((rts K a b (n + 1) 0).map (K.mul (K.mul a b))).map (K.mul (LibTlatUpPow.pw K b (n + 1 + 2))) ++ []))) := by
  rw [rts_idx K a b (show n + n + 4 = (n + 1) + (n + 2) + 1 from by lib_nat), rts_cut K a b (n + 2) (n + 1) 0,
    show 0 + (n + 1) + 1 = n + 2 from by lib_nat]
  show List.Perm (((rts K a b (n + 1) 0).map (K.mul (LibTlatUpPow.pw K a (n + 2 + 1)))
      ++ (K.mul (LibTlatUpPow.pw K a (n + 1 + 1)) (LibTlatUpPow.pw K b (n + 2)) :: rts K a b (n + 1) (n + 2 + 1))).map
        (K.mul (K.mul a b))) _
  rw [rts_shift_pw K a b (n + 1) (n + 2 + 1), map_app']
  show List.Perm (((rts K a b (n + 1) 0).map (K.mul (LibTlatUpPow.pw K a (n + 2 + 1)))).map (K.mul (K.mul a b))
      ++ (K.mul (K.mul a b) (K.mul (LibTlatUpPow.pw K a (n + 1 + 1)) (LibTlatUpPow.pw K b (n + 2)))
        :: ((rts K a b (n + 1) 0).map (K.mul (LibTlatUpPow.pw K b (n + 2 + 1)))).map (K.mul (K.mul a b))))
    (K.mul (LibTlatUpPow.pw K a (n + 1 + 2)) (LibTlatUpPow.pw K b (n + 1 + 2))
      :: (((rts K a b (n + 1) 0).map (K.mul (K.mul a b))).map (K.mul (LibTlatUpPow.pw K a (n + 1 + 2)))
        ++ (((rts K a b (n + 1) 0).map (K.mul (K.mul a b))).map (K.mul (LibTlatUpPow.pw K b (n + 1 + 2))) ++ [])))
  rw [← map_mul_mul K, ← map_mul_mul K, ← map_mul_mul K, ← map_mul_mul K, app_nil',
    map_c K (show K.mul (K.mul a b) (LibTlatUpPow.pw K a (n + 2 + 1))
      = K.mul (LibTlatUpPow.pw K a (n + 1 + 2)) (K.mul a b) from by
        show K.mul (K.mul a b) (LibTlatUpPow.pw K a (n + 1 + 2)) = _; lib_ring),
    map_c K (show K.mul (K.mul a b) (LibTlatUpPow.pw K b (n + 2 + 1))
      = K.mul (LibTlatUpPow.pw K b (n + 1 + 2)) (K.mul a b) from by
        show K.mul (K.mul a b) (LibTlatUpPow.pw K b (n + 1 + 2)) = _; lib_ring),
    show K.mul (K.mul a b) (K.mul (LibTlatUpPow.pw K a (n + 1 + 1)) (LibTlatUpPow.pw K b (n + 2)))
      = K.mul (LibTlatUpPow.pw K a (n + 1 + 2)) (LibTlatUpPow.pw K b (n + 1 + 2)) from by
      show K.mul (K.mul a b) (K.mul (LibTlatUpPow.pw K a (n + 1 + 1)) (LibTlatUpPow.pw K b (n + 1 + 1)))
        = K.mul (K.mul (LibTlatUpPow.pw K a (n + 1 + 1)) a) (K.mul (LibTlatUpPow.pw K b (n + 1 + 1)) b)
      lib_ring]
  exact List.Perm.symm (perm_middle' _ _ _)

/-- **Lambda^2(Sym^(n+1)) is a permutation of det · pl n.** -/
theorem alt2_perm : ∀ n : Nat, List.Perm (alt2L K (rts K a b (n + 1) 0)) ((pl K a b n).map (K.mul (K.mul a b)))
  | 0 => by
    show List.Perm [K.mul (K.mul (K.mul K.one a) K.one) (K.mul K.one b)] [K.mul (K.mul a b) K.one]
    rw [show K.mul (K.mul (K.mul K.one a) K.one) (K.mul K.one b) = K.mul (K.mul a b) K.one from by lib_ring]
  | 1 => by
    show List.Perm [K.mul (K.mul (K.mul (K.mul K.one a) a) K.one) (K.mul (K.mul K.one a) (K.mul K.one b)),
        K.mul (K.mul (K.mul (K.mul K.one a) a) K.one) (K.mul (K.mul K.one b) b),
        K.mul (K.mul (K.mul K.one a) (K.mul K.one b)) (K.mul (K.mul K.one b) b)]
      [K.mul (K.mul a b) (K.mul (K.mul (K.mul K.one a) a) K.one), K.mul (K.mul a b) (K.mul (K.mul K.one a) (K.mul K.one b)),
        K.mul (K.mul a b) (K.mul (K.mul K.one b) b)]
    rw [show K.mul (K.mul (K.mul (K.mul K.one a) a) K.one) (K.mul (K.mul K.one a) (K.mul K.one b))
          = K.mul (K.mul a b) (K.mul (K.mul (K.mul K.one a) a) K.one) from by lib_ring,
      show K.mul (K.mul (K.mul (K.mul K.one a) a) K.one) (K.mul (K.mul K.one b) b)
          = K.mul (K.mul a b) (K.mul (K.mul K.one a) (K.mul K.one b)) from by lib_ring,
      show K.mul (K.mul (K.mul K.one a) (K.mul K.one b)) (K.mul (K.mul K.one b) b)
          = K.mul (K.mul a b) (K.mul (K.mul K.one b) b) from by lib_ring]
  | n + 2 => by
    refine List.Perm.trans (LibEsymAlt2Perm.alt2L_perm K (LibEsymSymLBridge.rts_two K a b (n + 1))) ?_
    refine List.Perm.trans (alt2_app K _ _) ?_
    rw [alt2_map]
    refine List.Perm.trans (perm_app_left' _ (perm_app_left' _ (perm_map' _ (alt2_perm n)))) ?_
    show List.Perm _ ((rts K a b (n + n + 4) 0 ++ ((pl K a b n).map (K.mul (K.mul a b))).map (K.mul (K.mul a b))).map
      (K.mul (K.mul a b)))
    rw [map_app', map_mul_mul K (K.mul a b) (K.mul a b) ((pl K a b n).map (K.mul (K.mul a b)))]
    refine List.Perm.trans ?_ (perm_app_right' _ (List.Perm.symm (rts_mid2 K a b n)))
    rw [app_assoc']
    exact perm_refl' _
end

end LibEsymAlt2Perm2

#print axioms LibEsymAlt2Perm2.rts_mid2
#print axioms LibEsymAlt2Perm2.alt2_perm
