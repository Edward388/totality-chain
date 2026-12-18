/-
  lib/EsymSym2Perm.lean — T46 shared library: Sym^2(Sym^n) is a permutation of the closed form pl n (the
  permutation strengthening of lib/EsymPlethClosed.sym2_closed).
    rts_cut       rts (p+q+1) j = a^(q+1) · rts p j ++ rts q (j+p+1)
    rts_shift_pw  rts i j = b^j · rts i 0
    rts_mid       rts (2n+4) 0 ~ Sym^2[a^(n+2), b^(n+2)] ++ a^(n+2)·det·rts n ++ b^(n+2)·det·rts n
    sym2_perm     sym2L (rts n 0) ~ pl n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymPlethClosed
import lib.EsymSq2App
import lib.EsymSqTrace
import lib.EsymSymLPerm
import lib.EsymSymDet

namespace LibEsymSym2Perm
open DetChain LibRing LibTlatSymEsym LibEsymSym2Alt2 LibEsymProdL LibEsymProdAlg LibEsymPermCG LibEsymCGAll
  LibEsymPlethClosed LibEsymSq2App LibEsymSqTrace LibEsymSymDet

section
variable {V : Type} (K : CRing V) (a b : V)

theorem rts_cut (q : Nat) : ∀ p j : Nat,
    rts K a b (p + q + 1) j = (rts K a b p j).map (K.mul (LibTlatUpPow.pw K a (q + 1))) ++ rts K a b q (j + p + 1)
  | 0, j => by
    rw [show 0 + q + 1 = q + 1 from by lib_nat, show j + 0 + 1 = j + 1 from rfl]
    show K.mul (LibTlatUpPow.pw K a (q + 1)) (LibTlatUpPow.pw K b j) :: rts K a b q (j + 1)
      = [K.mul (LibTlatUpPow.pw K a (q + 1)) (LibTlatUpPow.pw K b j)] ++ rts K a b q (j + 1)
    rfl
  | p + 1, j => by
    rw [show p + 1 + q + 1 = (p + q + 1) + 1 from by lib_nat]
    show K.mul (LibTlatUpPow.pw K a (p + q + 1 + 1)) (LibTlatUpPow.pw K b j) :: rts K a b (p + q + 1) (j + 1)
      = K.mul (LibTlatUpPow.pw K a (q + 1)) (K.mul (LibTlatUpPow.pw K a (p + 1)) (LibTlatUpPow.pw K b j))
        :: ((rts K a b p (j + 1)).map (K.mul (LibTlatUpPow.pw K a (q + 1))) ++ rts K a b q (j + (p + 1) + 1))
    rw [rts_cut q p (j + 1), show j + 1 + p + 1 = j + (p + 1) + 1 from by lib_nat,
      show LibTlatUpPow.pw K a (p + q + 1 + 1) = K.mul (LibTlatUpPow.pw K a (q + 1)) (LibTlatUpPow.pw K a (p + 1)) from by
        rw [show p + q + 1 + 1 = (q + 1) + (p + 1) from by lib_nat]; exact pw_add K a (q + 1) (p + 1),
      show K.mul (K.mul (LibTlatUpPow.pw K a (q + 1)) (LibTlatUpPow.pw K a (p + 1))) (LibTlatUpPow.pw K b j)
        = K.mul (LibTlatUpPow.pw K a (q + 1)) (K.mul (LibTlatUpPow.pw K a (p + 1)) (LibTlatUpPow.pw K b j)) from by lib_ring]

theorem rts_shift_pw (i : Nat) : ∀ j : Nat, rts K a b i j = (rts K a b i 0).map (K.mul (LibTlatUpPow.pw K b j))
  | 0 => (map_one K _).symm
  | j + 1 => by
    rw [LibEsymCGStep.rts_shift_be K a b i j, rts_shift_pw i j, ← map_mul_mul K,
      map_c K (show K.mul b (LibTlatUpPow.pw K b j) = LibTlatUpPow.pw K b (j + 1) from by show _ = K.mul (LibTlatUpPow.pw K b j) b; lib_ring)]

theorem rts_mid (n : Nat) : List.Perm (rts K a b (n + n + 4) 0)
    (sym2L K [LibTlatUpPow.pw K a (n + 2), LibTlatUpPow.pw K b (n + 2)]
      ++ (((rts K a b n 0).map (K.mul (K.mul a b))).map (K.mul (LibTlatUpPow.pw K a (n + 2)))
        ++ (((rts K a b n 0).map (K.mul (K.mul a b))).map (K.mul (LibTlatUpPow.pw K b (n + 2))) ++ []))) := by
  rw [rts_idx K a b (show n + n + 4 = (n + (n + 2) + 1) + 1 from by lib_nat)]
  show List.Perm (K.mul (LibTlatUpPow.pw K a (n + (n + 2) + 1 + 1)) (LibTlatUpPow.pw K b 0) :: rts K a b (n + (n + 2) + 1) 1) _
  rw [rts_cut K a b (n + 2) n 1, show 1 + n + 1 = (n + 1) + 1 from by lib_nat]
  show List.Perm (_ :: (_ ++ (K.mul (LibTlatUpPow.pw K a (n + 1 + 1)) (LibTlatUpPow.pw K b (n + 2)) :: rts K a b (n + 1) (n + 2 + 1)))) _
  rw [LibEsymSymLBridge.rts_snoc K a b n (n + 2 + 1), rts_shift_pw K a b n 1, rts_shift_pw K a b n (n + 2 + 1),
    ← map_mul_mul K, ← map_mul_mul K, ← map_mul_mul K, ← map_mul_mul K,
    map_c K (show K.mul (LibTlatUpPow.pw K a (n + 2 + 1)) (LibTlatUpPow.pw K b 1) = K.mul (LibTlatUpPow.pw K a (n + 2)) (K.mul a b) from by
      show K.mul (K.mul (LibTlatUpPow.pw K a (n + 2)) a) (K.mul K.one b) = _; lib_ring),
    map_c K (show K.mul a (LibTlatUpPow.pw K b (n + 2 + 1)) = K.mul (LibTlatUpPow.pw K b (n + 2)) (K.mul a b) from by
      show K.mul a (K.mul (LibTlatUpPow.pw K b (n + 2)) b) = _; lib_ring),
    show K.mul (LibTlatUpPow.pw K a (n + (n + 2) + 1 + 1)) (LibTlatUpPow.pw K b 0) = K.mul (LibTlatUpPow.pw K a (n + 2)) (LibTlatUpPow.pw K a (n + 2)) from by
      rw [show n + (n + 2) + 1 + 1 = (n + 2) + (n + 2) from by lib_nat, pw_add K a (n + 2) (n + 2)]
      show K.mul _ K.one = _; lib_ring,
    show LibTlatUpPow.pw K b (n + 1 + (n + 2 + 1)) = K.mul (LibTlatUpPow.pw K b (n + 2)) (LibTlatUpPow.pw K b (n + 2)) from by
      rw [show n + 1 + (n + 2 + 1) = (n + 2) + (n + 2) from by lib_nat]; exact pw_add K b (n + 2) (n + 2)]
  show List.Perm (K.mul (LibTlatUpPow.pw K a (n + 2)) (LibTlatUpPow.pw K a (n + 2))
      :: ((rts K a b n 0).map (K.mul (K.mul (LibTlatUpPow.pw K a (n + 2)) (K.mul a b)))
        ++ (K.mul (LibTlatUpPow.pw K a (n + 1 + 1)) (LibTlatUpPow.pw K b (n + 2))
          :: ((rts K a b n 0).map (K.mul (K.mul (LibTlatUpPow.pw K b (n + 2)) (K.mul a b)))
            ++ [K.mul (LibTlatUpPow.pw K b (n + 2)) (LibTlatUpPow.pw K b (n + 2))]))))
    (K.mul (LibTlatUpPow.pw K a (n + 2)) (LibTlatUpPow.pw K a (n + 2)) :: K.mul (LibTlatUpPow.pw K a (n + 2)) (LibTlatUpPow.pw K b (n + 2))
      :: K.mul (LibTlatUpPow.pw K b (n + 2)) (LibTlatUpPow.pw K b (n + 2))
        :: ((rts K a b n 0).map (K.mul (K.mul (LibTlatUpPow.pw K a (n + 2)) (K.mul a b)))
          ++ ((rts K a b n 0).map (K.mul (K.mul (LibTlatUpPow.pw K b (n + 2)) (K.mul a b))) ++ [])))
  refine List.Perm.cons _ ?_
  refine List.Perm.trans (List.Perm.symm (perm_middle' _ _ _)) (List.Perm.cons _ ?_)
  rw [app_nil', ← app_assoc']
  refine List.Perm.symm ?_
  have h := perm_middle' (K.mul (LibTlatUpPow.pw K b (n + 2)) (LibTlatUpPow.pw K b (n + 2))) []
    ((rts K a b n 0).map (K.mul (K.mul (LibTlatUpPow.pw K a (n + 2)) (K.mul a b)))
      ++ (rts K a b n 0).map (K.mul (K.mul (LibTlatUpPow.pw K b (n + 2)) (K.mul a b))))
  rw [app_nil'] at h
  exact h
/-- **Sym^2(Sym^n) is a permutation of the closed form pl n.** -/
theorem sym2_perm : ∀ n : Nat, List.Perm (sym2L K (rts K a b n 0)) (pl K a b n)
  | 0 => by
    show List.Perm [K.mul K.one K.one] [K.one]
    rw [show K.mul K.one K.one = K.one from by lib_ring]
  | 1 => by
    show List.Perm [K.mul (K.mul (K.mul K.one a) K.one) (K.mul (K.mul K.one a) K.one),
        K.mul (K.mul (K.mul K.one a) K.one) (K.mul K.one b), K.mul (K.mul K.one b) (K.mul K.one b)]
      [K.mul (K.mul (K.mul K.one a) a) K.one, K.mul (K.mul K.one a) (K.mul K.one b), K.mul (K.mul K.one b) b]
    rw [show K.mul (K.mul (K.mul K.one a) K.one) (K.mul (K.mul K.one a) K.one) = K.mul (K.mul (K.mul K.one a) a) K.one
          from by lib_ring,
      show K.mul (K.mul (K.mul K.one a) K.one) (K.mul K.one b) = K.mul (K.mul K.one a) (K.mul K.one b) from by lib_ring,
      show K.mul (K.mul K.one b) (K.mul K.one b) = K.mul (K.mul K.one b) b from by lib_ring]
  | n + 2 => by
    refine List.Perm.trans (LibEsymSymLPerm.sym2L_perm K (LibEsymSymLBridge.rts_two K a b n)) ?_
    refine List.Perm.trans (sym2_app K _ _) ?_
    rw [sym2_map]
    refine List.Perm.trans (perm_app_left' _ (perm_app_left' _ (perm_map' _ (sym2_perm n)))) ?_
    show List.Perm _ (rts K a b (n + n + 4) 0 ++ ((pl K a b n).map (K.mul (K.mul a b))).map (K.mul (K.mul a b)))
    rw [← map_mul_mul K]
    refine List.Perm.trans ?_ (perm_app_right' _ (List.Perm.symm (rts_mid K a b n)))
    rw [app_assoc']
    exact perm_refl' _
end

end LibEsymSym2Perm

#print axioms LibEsymSym2Perm.rts_cut
#print axioms LibEsymSym2Perm.rts_shift_pw
#print axioms LibEsymSym2Perm.rts_mid
#print axioms LibEsymSym2Perm.sym2_perm
