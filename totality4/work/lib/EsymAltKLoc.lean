/-
  lib/EsymAltKLoc.lean — T46 shared library: local factors of exterior powers.
    pfc          pfc A B j a = product (Cauchy product of coefficient sequences) over t = 0..j of
                 the local factors of Lambda^(a+t) A (x) Lambda^(j-t) B
    pf_cva       pf (cva A B j a) = pfc A B j a
    pf_altk_app  L(Lambda^k (A ⊕ B)) = product over i + j = k of L(Lambda^i A ⊗ Lambda^j B)   (as coefficients)
    pf_contra    for paired root lists (x_t x'_t = c, ln L = j + 1):
                 det L · L' ~ c · Lambda^j L   (Lambda^(n-1) is the contragredient twisted by det / c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKDual
import lib.EsymLocalFacSq

namespace LibEsymAltKLoc
open DetChain LibRing LibNewton LibEsymProdL LibEsymProdAlg LibEsymCGAll LibEsymAltK LibEsymAltKSum LibEsymLocalFac
  LibEsymSymDet

section
variable {V : Type} (K : CRing V)

def pfc (A B : List V) : Nat → Nat → Nat → V
  | 0, a => pf K (prodList K (altk K A a) (altk K B 0))
  | j + 1, a => cv K (pf K (prodList K (altk K A a) (altk K B (j + 1)))) (pfc A B j (a + 1))

theorem pf_cva (A B : List V) : ∀ (j a t : Nat), pf K (cva K A B j a) t = pfc K A B j a t
  | 0, _, _ => rfl
  | j + 1, a, t => by
    show pf K (prodList K (altk K A a) (altk K B (j + 1)) ++ cva K A B j (a + 1)) t
      = cv K (pf K (prodList K (altk K A a) (altk K B (j + 1)))) (pfc K A B j (a + 1)) t
    rw [pf_app]
    exact cv_ext K t _ _ _ _ (fun _ => rfl) (fun s => pf_cva A B j (a + 1) s)

/-- **Local factor of an exterior power of a direct sum.** -/
theorem pf_altk_app (A B : List V) (k t : Nat) : pf K (altk K (A ++ B) k) t = pfc K A B k 0 t := by
  rw [LibEsymLocalFacSq.pf_perm K (altk_app K B A k) t, pf_cva]

/-- **Lambda^(n-1) is the contragredient up to det / c.** -/
theorem pf_contra (c : V) (L L' : List V) (j : Nat) (hn : ln L = j + 1) (hp : LibEsymDual.paired K c L L') :
    List.Perm (L'.map (K.mul (prd K L))) ((altk K L j).map (K.mul c)) := by
  have h := LibEsymAltKDual.altk_dual K c L L' 1 j hn hp
  rw [altk_one, ← LibEsymPermCG.map_mul_mul K (prd K L) K.one L',
    map_c K (show K.mul (prd K L) K.one = prd K L from by lib_ring),
    map_c K (show LibTlatUpPow.pw K c 1 = c from by show K.mul K.one c = c; lib_ring)] at h
  exact h
end

end LibEsymAltKLoc

#print axioms LibEsymAltKLoc.pf_cva
#print axioms LibEsymAltKLoc.pf_altk_app
#print axioms LibEsymAltKLoc.pf_contra
