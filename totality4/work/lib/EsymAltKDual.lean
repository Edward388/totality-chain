/-
  lib/EsymAltKDual.lean — T46 shared library: duality of exterior powers for paired root lists.
  If x_t x'_t = c for all t and n = ln L = j + k, then
    Lambda^k L' scaled by det L  ~  Lambda^j L scaled by c^k          (altk_dual)
  (each k-subset S of L' corresponds to the complement of S in L: x'_S det L = c^k x_(complement)).
  Taking traces: det L · e_k(L') = c^k · e_(n-k)(L)  (esym_dual), the functional equation of Lambda^k.
    paired_ln    paired lists have the same length
    scl          rescaling both sides of a permutation of scaled lists
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKPerm

namespace LibEsymAltKDual
open DetChain LibRing LibNewton LibEsymProdAlg LibEsymPermCG LibEsymCGAll LibEsymAltK LibEsymAltKSum LibEsymDual
  LibEsymSymDet LibEsymSymPowH LibEsymSymPowTr

section
variable {V : Type} (K : CRing V)

theorem paired_ln (c : V) : ∀ (L L' : List V), paired K c L L' → ln L = ln L'
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: L, _ :: L', h => by
    show ln L + 1 = ln L' + 1
    rw [paired_ln c L L' h.2]

theorem scl {U W : List V} {p q : V} (s p' q' : V) (hp : K.mul s p = p') (hq : K.mul s q = q')
    (h : List.Perm (U.map (K.mul p)) (W.map (K.mul q))) : List.Perm (U.map (K.mul p')) (W.map (K.mul q')) := by
  have h2 := perm_map' (K.mul s) h
  rw [← map_mul_mul K s p U, ← map_mul_mul K s q W, hp, hq] at h2
  exact h2

/-- **Duality of exterior powers for paired root lists.** -/
theorem altk_dual (c : V) : ∀ (L L' : List V) (k j : Nat), ln L = j + k → paired K c L L' →
    List.Perm ((altk K L' k).map (K.mul (prd K L))) ((altk K L j).map (K.mul (LibTlatUpPow.pw K c k)))
  | [], [], 0, 0, _, _ => perm_refl' _
  | [], [], _ + 1, _, hn, _ => absurd hn (fun h => Nat.noConfusion h)
  | [], [], 0, _ + 1, hn, _ => absurd hn (fun h => Nat.noConfusion h)
  | [], _ :: _, _, _, _, hp => nomatch hp
  | _ :: _, [], _, _, _, hp => nomatch hp
  | x :: L, x' :: L', 0, j, hn, _ => by
    have hn' : ln L + 1 = j := hn
    subst hn'
    show List.Perm ((altk K (x' :: L') 0).map (K.mul (K.mul x (prd K L))))
      ((altk K (x :: L) (ln (x :: L))).map (K.mul K.one))
    rw [altk_zero, altk_top]
    show List.Perm [K.mul (K.mul x (prd K L)) K.one] [K.mul K.one (K.mul x (prd K L))]
    rw [show K.mul (K.mul x (prd K L)) K.one = K.mul K.one (K.mul x (prd K L)) from by lib_ring]
  | x :: L, x' :: L', k + 1, 0, hn, hp => by
    have hn' : ln L = 0 + k := Nat.succ.inj hn
    have e : altk K L' (k + 1) = [] := by
      have hb := altk_big K L' 0
      rw [show ln L' + 0 + 1 = k + 1 from by rw [← paired_ln K c L L' hp.2, hn']; lib_nat] at hb
      exact hb
    have ih := altk_dual c L L' k 0 hn' hp.2
    rw [altk_zero] at ih
    show List.Perm (((altk K L' k).map (K.mul x') ++ altk K L' (k + 1)).map (K.mul (K.mul x (prd K L))))
      ((altk K (x :: L) 0).map (K.mul (LibTlatUpPow.pw K c (k + 1))))
    rw [e, app_nil', altk_zero, ← map_mul_mul K (K.mul x (prd K L)) x' (altk K L' k)]
    exact scl K c _ _ (show K.mul c (prd K L) = K.mul (K.mul x (prd K L)) x' from by rw [← hp.1]; lib_ring)
      (show K.mul c (LibTlatUpPow.pw K c k) = LibTlatUpPow.pw K c (k + 1) from by
        show _ = K.mul (LibTlatUpPow.pw K c k) c; lib_ring) ih
  | x :: L, x' :: L', k + 1, j + 1, hn, hp => by
    have hn1 : ln L = (j + 1) + k := Nat.succ.inj hn
    have hn2 : ln L = j + (k + 1) := by rw [hn1]; lib_nat
    have ih1 := altk_dual c L L' k (j + 1) hn1 hp.2
    have ih2 := altk_dual c L L' (k + 1) j hn2 hp.2
    show List.Perm (((altk K L' k).map (K.mul x') ++ altk K L' (k + 1)).map (K.mul (K.mul x (prd K L))))
      (((altk K L j).map (K.mul x) ++ altk K L (j + 1)).map (K.mul (LibTlatUpPow.pw K c (k + 1))))
    rw [map_app', map_app', ← map_mul_mul K (K.mul x (prd K L)) x' (altk K L' k),
      ← map_mul_mul K (LibTlatUpPow.pw K c (k + 1)) x (altk K L j)]
    have a1 := scl K c _ _ (show K.mul c (prd K L) = K.mul (K.mul x (prd K L)) x' from by rw [← hp.1]; lib_ring)
      (show K.mul c (LibTlatUpPow.pw K c k) = LibTlatUpPow.pw K c (k + 1) from by
        show _ = K.mul (LibTlatUpPow.pw K c k) c; lib_ring) ih1
    have b1 := scl K x _ _ (show K.mul x (prd K L) = K.mul x (prd K L) from rfl)
      (show K.mul x (LibTlatUpPow.pw K c (k + 1)) = K.mul (LibTlatUpPow.pw K c (k + 1)) x from by lib_ring) ih2
    exact List.Perm.trans (perm_app_comm' _ _)
      (List.Perm.trans (perm_app_right' _ b1) (perm_app_left' _ a1))

/-- **Functional equation of Lambda^k: det L · e_k(L') = c^k · e_j(L) when ln L = j + k.** -/
theorem esym_dual (c : V) (L L' : List V) (k j : Nat) (hn : ln L = j + k) (hp : paired K c L L') :
    K.mul (prd K L) (esym K L' k) = K.mul (LibTlatUpPow.pw K c k) (esym K L j) := by
  rw [← tr_altk K L' k, ← tr_altk K L j, ← tr_map K, ← tr_map K]
  exact tr_perm K (altk_dual K c L L' k j hn hp)
end

end LibEsymAltKDual

#print axioms LibEsymAltKDual.paired_ln
#print axioms LibEsymAltKDual.scl
#print axioms LibEsymAltKDual.altk_dual
#print axioms LibEsymAltKDual.esym_dual
