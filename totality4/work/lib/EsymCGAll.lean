/-
  lib/EsymCGAll.lean — T46 shared library: the Clebsch-Gordan rule for every pair, as a permutation of root lists:
    Sym^(m+n) tensor Sym^n  ~  Sym^(m+2n) ++ det Sym^(m+2n-2) ++ ... ++ det^n Sym^m.
    cgl m n          the right side, by cgl m 0 = Sym^m, cgl m (n+1) = Sym^(m+2n+2) ++ det (cgl m n)
    prod_cons_right  prodList L (x :: M) ~ L scaled by x ++ prodList L M
    cgl_key          cgl m (n+1) ~ al^(n+1) Sym^(m+n+1) ++ be (cgl (m+1) n)
    cg_perm          prodList (rts (m+n) 0) (rts n 0) ~ cgl m n          (induction on n, all m)
    cg_all           the same for every elementary symmetric sum
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymCG2
import lib.EsymCGStep
import lib.TlatUpPowMix

namespace LibEsymCGAll
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibEsymPieri LibEsymProdAlg LibEsymPermCG LibEsymCGStep

section
variable {V : Type} (K : CRing V)

theorem map_c {c c' : V} (h : c = c') (L : List V) : L.map (K.mul c) = L.map (K.mul c') := by rw [h]

theorem map_one : ∀ L : List V, L.map (K.mul K.one) = L
  | [] => rfl
  | x :: L => by
    show K.mul K.one x :: L.map (K.mul K.one) = x :: L
    rw [map_one L, show K.mul K.one x = x from by lib_ring]

theorem prod_cons_right (x : V) (M : List V) : ∀ L : List V,
    List.Perm (prodList K L (x :: M)) (L.map (K.mul x) ++ prodList K L M)
  | [] => List.Perm.nil
  | y :: L => by
    show List.Perm (K.mul y x :: (M.map (K.mul y) ++ prodList K L (x :: M)))
      (K.mul x y :: (L.map (K.mul x) ++ (M.map (K.mul y) ++ prodList K L M)))
    rw [show K.mul y x = K.mul x y from by lib_ring]
    refine List.Perm.cons _ ?_
    refine List.Perm.trans (perm_app_left' _ (prod_cons_right x M L)) ?_
    rw [← app_assoc', ← app_assoc']
    exact perm_app_right' _ (perm_app_comm' _ _)

variable (al be : V)

/-- The Clebsch-Gordan list: blocks det^t Sym^(m+2(n-t)), t = 0..n. -/
def cgl : Nat → Nat → List V
  | m, 0 => rts K al be m 0
  | m, n + 1 => rts K al be (m + n + n + 2) 0 ++ (cgl m n).map (K.mul (K.mul al be))

theorem rts_idx {a b : Nat} (h : a = b) : rts K al be a 0 = rts K al be b 0 := by rw [h]

theorem cgl_key : ∀ n m : Nat, List.Perm (cgl K al be m (n + 1))
    ((rts K al be (m + n + 1) 0).map (K.mul (LibTlatUpPow.pw K al (n + 1)))
      ++ (cgl K al be (m + 1) n).map (K.mul be))
  | 0, m => by
    show List.Perm (rts K al be (m + 1 + 1) 0 ++ (rts K al be m 0).map (K.mul (K.mul al be)))
      ((rts K al be (m + 1) 0).map (K.mul (LibTlatUpPow.pw K al 1)) ++ (rts K al be (m + 1) 0).map (K.mul be))
    have e1 : (rts K al be (m + 1) 0).map (K.mul (LibTlatUpPow.pw K al 1))
        = K.mul (LibTlatUpPow.pw K al (m + 1 + 1)) (LibTlatUpPow.pw K be 0)
          :: (rts K al be m 0).map (K.mul (K.mul al be)) := by
      rw [rts_succ_split K al be m]
      show K.mul (LibTlatUpPow.pw K al 1) (K.mul (LibTlatUpPow.pw K al (m + 1)) (LibTlatUpPow.pw K be 0))
          :: ((rts K al be m 0).map (K.mul be)).map (K.mul (LibTlatUpPow.pw K al 1)) = _
      rw [← map_mul_mul K, map_c K (show K.mul (LibTlatUpPow.pw K al 1) be = K.mul al be from by
          show K.mul (K.mul K.one al) be = _; lib_ring),
        show K.mul (LibTlatUpPow.pw K al 1) (K.mul (LibTlatUpPow.pw K al (m + 1)) (LibTlatUpPow.pw K be 0))
          = K.mul (LibTlatUpPow.pw K al (m + 1 + 1)) (LibTlatUpPow.pw K be 0) from by
          show K.mul (K.mul K.one al) _ = K.mul (K.mul (LibTlatUpPow.pw K al (m + 1)) al) _; lib_ring]
    rw [e1, rts_succ_split K al be (m + 1)]
    exact List.Perm.cons _ (perm_app_comm' _ _)
  | n + 1, m => by
    have ih := cgl_key n m
    show List.Perm (rts K al be (m + (n + 1) + (n + 1) + 2) 0
        ++ (cgl K al be m (n + 1)).map (K.mul (K.mul al be)))
      ((rts K al be (m + (n + 1) + 1) 0).map (K.mul (LibTlatUpPow.pw K al (n + 2)))
        ++ (rts K al be (m + 1 + n + n + 2) 0 ++ (cgl K al be (m + 1) n).map (K.mul (K.mul al be))).map (K.mul be))
    refine List.Perm.trans (perm_app_left' _ (perm_map' _ ih)) ?_
    rw [map_app', map_app', rts_idx K al be (show m + 1 + n + n + 2 = m + (n + 1) + (n + 1) + 1 from by lib_nat),
      rts_idx K al be (show m + (n + 1) + (n + 1) + 2 = m + (n + 1) + (n + 1) + 1 + 1 from rfl),
      rts_succ_split K al be (m + (n + 1) + (n + 1) + 1)]
    have e2 : (rts K al be (m + (n + 1) + 1) 0).map (K.mul (LibTlatUpPow.pw K al (n + 2)))
        = K.mul (LibTlatUpPow.pw K al (m + (n + 1) + (n + 1) + 1 + 1)) (LibTlatUpPow.pw K be 0)
          :: ((rts K al be (m + n + 1) 0).map (K.mul (LibTlatUpPow.pw K al (n + 1)))).map (K.mul (K.mul al be)) := by
      rw [rts_idx K al be (show m + (n + 1) + 1 = m + n + 1 + 1 from rfl), rts_succ_split K al be (m + n + 1)]
      show K.mul (LibTlatUpPow.pw K al (n + 2)) (K.mul (LibTlatUpPow.pw K al (m + n + 1 + 1)) (LibTlatUpPow.pw K be 0))
          :: ((rts K al be (m + n + 1) 0).map (K.mul be)).map (K.mul (LibTlatUpPow.pw K al (n + 2))) = _
      rw [← map_mul_mul K, ← map_mul_mul K, map_c K (show K.mul (LibTlatUpPow.pw K al (n + 2)) be
          = K.mul (K.mul al be) (LibTlatUpPow.pw K al (n + 1)) from by
          show K.mul (K.mul (LibTlatUpPow.pw K al (n + 1)) al) be = _; lib_ring)]
      rw [show LibTlatUpPow.pw K al (m + (n + 1) + (n + 1) + 1 + 1)
          = LibTlatUpPow.pw K al ((n + 2) + (m + n + 1 + 1)) from by
          rw [show m + (n + 1) + (n + 1) + 1 + 1 = (n + 2) + (m + n + 1 + 1) from by lib_nat],
        LibTlatUpPowMix.pw_add K al (n + 2) (m + n + 1 + 1),
        show K.mul (LibTlatUpPow.pw K al (n + 2)) (K.mul (LibTlatUpPow.pw K al (m + n + 1 + 1)) (LibTlatUpPow.pw K be 0))
          = K.mul (K.mul (LibTlatUpPow.pw K al (n + 2)) (LibTlatUpPow.pw K al (m + n + 1 + 1))) (LibTlatUpPow.pw K be 0)
          from by lib_ring]
    have e3 : ((cgl K al be (m + 1) n).map (K.mul (K.mul al be))).map (K.mul be)
        = ((cgl K al be (m + 1) n).map (K.mul be)).map (K.mul (K.mul al be)) := by
      rw [← map_mul_mul K, ← map_mul_mul K, map_c K (show K.mul be (K.mul al be) = K.mul (K.mul al be) be from by lib_ring)]
    rw [e2, e3]
    show List.Perm (_ :: ((rts K al be (m + (n + 1) + (n + 1) + 1) 0).map (K.mul be) ++ (_ ++ _)))
      (_ :: (_ ++ ((rts K al be (m + (n + 1) + (n + 1) + 1) 0).map (K.mul be) ++ _)))
    refine List.Perm.cons _ ?_
    rw [← app_assoc', ← app_assoc']
    exact perm_app_right' _ (perm_app_comm' _ _)

/-- **Clebsch-Gordan as a permutation of root lists.** -/
theorem cg_perm : ∀ n m : Nat, List.Perm (prodList K (rts K al be (m + n) 0) (rts K al be n 0)) (cgl K al be m n)
  | 0, m => by
    show List.Perm (prodList K (rts K al be m 0) [LibTlatUpPow.pw K be 0]) (rts K al be m 0)
    have e : (rts K al be m 0).map (K.mul (LibTlatUpPow.pw K be 0)) = rts K al be m 0 := map_one K _
    rw [LibEsymCG2.prod_single K, e]
  | n + 1, m => by
    rw [rts_succ_split K al be n]
    refine List.Perm.trans (prod_cons_right K _ _ _) ?_
    rw [prod_map_right K be]
    have ih := cg_perm n (m + 1)
    rw [rts_idx K al be (show m + 1 + n = m + (n + 1) from by lib_nat)] at ih
    refine List.Perm.trans (perm_app_left' _ (perm_map' _ ih)) ?_
    rw [map_c K (show K.mul (LibTlatUpPow.pw K al (n + 1)) (LibTlatUpPow.pw K be 0)
        = LibTlatUpPow.pw K al (n + 1) from by show K.mul _ K.one = _; lib_ring)]
    exact List.Perm.symm (cgl_key K al be n m)

/-- **Clebsch-Gordan for every coefficient.** -/
theorem cg_all (n m k : Nat) :
    esym K (prodList K (rts K al be (m + n) 0) (rts K al be n 0)) k = esym K (cgl K al be m n) k :=
  LibSymPerm.esym_perm K (cg_perm K al be n m) k
end

end LibEsymCGAll

#print axioms LibEsymCGAll.map_one
#print axioms LibEsymCGAll.prod_cons_right
#print axioms LibEsymCGAll.cgl_key
#print axioms LibEsymCGAll.cg_perm
#print axioms LibEsymCGAll.cg_all

#print axioms LibEsymCGAll.map_c
#print axioms LibEsymCGAll.rts_idx
