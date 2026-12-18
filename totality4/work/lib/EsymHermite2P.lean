/-
  lib/EsymHermite2P.lean — T46 shared library: Hermite reciprocity for m = 2 on root lists,
    Sym^n(Sym^2 [a, b]) ~ Sym^2(Sym^n [a, b])     (same e_k, every n and k)
  with the closed form pl n of lib/EsymPlethClosed:
    pl_perm     pl (n+1) ~ Sym^(n+1)(a^2, b^2) ++ ab · pl n
    symk_sym2   Sym^n(Sym^2 [a, b]) ~ pl n          (a permutation)
    hermite2_ee e_k(Sym^n(Sym^2 [a, b])) = e_k(Sym^2(Sym^n [a, b]))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymHermite2
import lib.EsymSymPowPerm

namespace LibEsymHermite2P
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymSym2Alt2 LibEsymSymPow LibEsymProdAlg LibEsymPermCG
  LibEsymCGAll LibEsymPlethClosed LibEsymPieri LibEsymHermite2 LibEsymSymPowApp

section
variable {V : Type} (K : CRing V) (a b : V)

theorem dd_map (N : List V) :
    N.map (K.mul (K.mul (K.mul a a) (K.mul b b))) = (N.map (K.mul (K.mul a b))).map (K.mul (K.mul a b)) := by
  rw [← map_mul_mul K, map_c K (show K.mul (K.mul a a) (K.mul b b) = K.mul (K.mul a b) (K.mul a b) from by lib_ring)]

theorem top2 (m : Nat) :
    [LibTlatUpPow.pw K (K.mul a a) (m + 2), LibTlatUpPow.pw K (K.mul b b) (m + 2)]
      = [LibTlatUpPow.pw K a (m + m + 2 + 2), LibTlatUpPow.pw K b (m + m + 2 + 2)] := by
  rw [pw_mul2, pw_mul2, show m + 2 + (m + 2) = m + m + 2 + 2 from by lib_nat]

theorem pl_perm : ∀ n : Nat, List.Perm (pl K a b (n + 1))
    (rts K (K.mul a a) (K.mul b b) (n + 1) 0 ++ (pl K a b n).map (K.mul (K.mul a b)))
  | 0 => by
    show List.Perm (rts K a b (0 + 2) 0) (rts K (K.mul a a) (K.mul b b) 1 0 ++ (rts K a b 0 0).map (K.mul (K.mul a b)))
    refine List.Perm.trans (LibEsymSymLBridge.rts_two K a b 0) ?_
    show List.Perm ([LibTlatUpPow.pw K a 2, LibTlatUpPow.pw K b 2] ++ _)
      ([K.mul (K.mul K.one (K.mul a a)) K.one, K.mul K.one (K.mul b b)] ++ _)
    rw [show K.mul (K.mul K.one (K.mul a a)) K.one = LibTlatUpPow.pw K a 2 from by
        show _ = K.mul (K.mul K.one a) a; lib_ring,
      show K.mul K.one (K.mul b b) = LibTlatUpPow.pw K b 2 from by show _ = K.mul (K.mul K.one b) b; lib_ring]
  | 1 => by
    show List.Perm (rts K a b (0 + 0 + 4) 0 ++ ((rts K a b 0 0).map (K.mul (K.mul a b))).map (K.mul (K.mul a b)))
      (rts K (K.mul a a) (K.mul b b) (0 + 2) 0 ++ (rts K a b 2 0).map (K.mul (K.mul a b)))
    refine List.Perm.trans (perm_app_right' _ (LibEsymSymLBridge.rts_two K a b 2)) ?_
    refine List.Perm.trans ?_ (perm_app_right' _ (List.Perm.symm (LibEsymSymLBridge.rts_two K (K.mul a a) (K.mul b b) 0)))
    rw [top2, dd_map, show rts K (K.mul a a) (K.mul b b) 0 0 = rts K a b 0 0 from rfl, app_assoc', app_assoc']
    exact perm_app_left' _ (perm_app_comm' _ _)
  | n + 2 => by
    show List.Perm (rts K a b (n + 1 + (n + 1) + 4) 0 ++ ((pl K a b (n + 1)).map (K.mul (K.mul a b))).map (K.mul (K.mul a b)))
      (rts K (K.mul a a) (K.mul b b) (n + 1 + 2) 0
        ++ (rts K a b (n + n + 4) 0 ++ ((pl K a b n).map (K.mul (K.mul a b))).map (K.mul (K.mul a b))).map (K.mul (K.mul a b)))
    rw [rts_idx K a b (show n + 1 + (n + 1) + 4 = (n + n + 4) + 2 from by lib_nat)]
    refine List.Perm.trans (perm_app_right' _ (LibEsymSymLBridge.rts_two K a b (n + n + 4))) ?_
    refine List.Perm.trans (perm_app_left' _ (perm_map' _ (perm_map' _ (pl_perm n)))) ?_
    refine List.Perm.trans ?_ (perm_app_right' _
      (List.Perm.symm (LibEsymSymLBridge.rts_two K (K.mul a a) (K.mul b b) (n + 1))))
    rw [map_app', map_app', map_app', top2, dd_map, show n + 1 + (n + 1) + 2 + 2 = n + n + 4 + 2 from by lib_nat]
    exact swap_mid _ _ _ _

/-- **Sym^n(Sym^2 [a, b]) is a permutation of the closed form pl n.** -/
theorem symk_sym2 : ∀ n : Nat, List.Perm (symk K (sym2L K [a, b]) n) (pl K a b n) := by
  intro n
  refine List.Perm.trans (LibEsymSymPowPerm.symk_perm K
    (List.Perm.swap (K.mul a b) (K.mul a a) [K.mul b b]) n) ?_
  induction n with
  | zero => exact perm_refl' _
  | succ n ih =>
    show List.Perm ((symk K [K.mul a b, K.mul a a, K.mul b b] n).map (K.mul (K.mul a b))
      ++ symk K [K.mul a a, K.mul b b] (n + 1)) _
    rw [symk_std K]
    refine List.Perm.trans (perm_app_comm' _ _) ?_
    refine List.Perm.trans (perm_app_left' _ (perm_map' _ ih)) ?_
    exact List.Perm.symm (pl_perm K a b n)

/-- **Hermite reciprocity, m = 2: Sym^n(Sym^2) and Sym^2(Sym^n) have the same e_k.** -/
theorem hermite2_ee (n : Nat) : ee K (symk K (sym2L K [a, b]) n) (sym2L K (symk K [a, b] n)) := by
  rw [symk_std K a b n]
  exact ee_trans K (LibSymPerm.esym_perm K (symk_sym2 K a b n)) (fun k => Eq.symm (sym2_closed K a b n k))
end

end LibEsymHermite2P

#print axioms LibEsymHermite2P.dd_map
#print axioms LibEsymHermite2P.top2
#print axioms LibEsymHermite2P.pl_perm
#print axioms LibEsymHermite2P.symk_sym2
#print axioms LibEsymHermite2P.hermite2_ee
