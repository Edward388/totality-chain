/-
  lib/EsymAdams3.lean — T46 shared library: Adams operations, pairings, determinants and twists.
    paired_psi    paired c L L'  ⇒  paired (c^j) (psi^j L) (psi^j L')
    prd_psi       det(psi^j L) = det(L)^j
    pj_dual       det(L)^j p_j(Lambda^k L') = (c^j)^k p_j(Lambda^i L)      (ln L = i + k)
    pj_scale      p_j(c · L) = c^j p_j(L)
    pj_twist      p_j(Lambda^k(L ⊗ [y])) = (y^k)^j p_j(Lambda^k L)
    pj_rts        p_j(Sym^N [a, b]) = h_N(a^j, b^j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAdams2
import lib.EsymAltKDual
import lib.EsymAltKGL2

namespace LibEsymAdams3
open DetChain LibRing LibNewton LibHDual LibEsymProdL LibEsymSymPowH LibEsymAltKChar LibEsymSymPow LibEsymAltK
  LibEsymAdams LibEsymDual LibEsymSymDet LibTlatSymEsym

section
variable {V : Type} (K : CRing V)

theorem paired_psi (c : V) (j : Nat) : ∀ (L L' : List V), paired K c L L' →
    paired K (LibTlatUpPow.pw K c j) (psi K j L) (psi K j L')
  | [], [], _ => trivial
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: L, x' :: L', h => by
    refine ⟨?_, paired_psi c j L L' h.2⟩
    show K.mul (LibTlatUpPow.pw K x j) (LibTlatUpPow.pw K x' j) = _
    rw [← pw_hom, h.1]

theorem prd_psi (j : Nat) : ∀ L : List V, prd K (psi K j L) = LibTlatUpPow.pw K (prd K L) j
  | [] => (LibEsymAltKPow.pw_one K j).symm
  | x :: L => by
    show K.mul (LibTlatUpPow.pw K x j) (prd K (psi K j L)) = LibTlatUpPow.pw K (K.mul x (prd K L)) j
    rw [prd_psi j L, pw_hom]

theorem ln_psi (j : Nat) : ∀ L : List V, ln (psi K j L) = ln L
  | [] => rfl
  | x :: L => by
    show ln (psi K j L) + 1 = ln L + 1
    rw [ln_psi j L]

/-- **Duality for the power-sum characters of exterior powers.** -/
theorem pj_dual (c : V) (L L' : List V) (j k i : Nat) (hn : ln L = i + k) (hp : paired K c L L') :
    K.mul (LibTlatUpPow.pw K (prd K L) j) (pj K (altk K L' k) j)
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K c j) k) (pj K (altk K L i) j) := by
  rw [← prd_psi, ← LibEsymAltKNewton.esym_pow, ← LibEsymAltKNewton.esym_pow]
  exact LibEsymAltKDual.esym_dual K _ (psi K j L) (psi K j L') k i ((ln_psi K j L).trans hn) (paired_psi K c j L L' hp)

theorem pj_scale (c : V) (L : List V) (j : Nat) :
    pj K (L.map (K.mul c)) j = K.mul (LibTlatUpPow.pw K c j) (pj K L j) := by
  show tr K ((L.map (K.mul c)).map (fun x => LibTlatUpPow.pw K x j)) = _
  rw [LibEsymAltKQBinEe.map_pw_mul, tr_map]; rfl

theorem pj_twist (y : V) (L : List V) (k j : Nat) :
    pj K (altk K (prodList K L [y]) k) j = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K y k) j) (pj K (altk K L k) j) := by
  rw [LibEsymAltKGL2.altk_twist, pj_scale]

theorem pj_rts (a b : V) (N : Nat) (j : Nat) :
    pj K (rts K a b N 0) j = tr K (rts K (LibTlatUpPow.pw K a j) (LibTlatUpPow.pw K b j) N 0) := by
  show tr K ((rts K a b N 0).map (fun x => LibTlatUpPow.pw K x j)) = _
  rw [LibEsymAltKPow.rts_pow]
end

end LibEsymAdams3

#print axioms LibEsymAdams3.paired_psi
#print axioms LibEsymAdams3.prd_psi
#print axioms LibEsymAdams3.ln_psi
#print axioms LibEsymAdams3.pj_dual
#print axioms LibEsymAdams3.pj_scale
#print axioms LibEsymAdams3.pj_twist
#print axioms LibEsymAdams3.pj_rts
