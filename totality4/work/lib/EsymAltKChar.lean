/-
  lib/EsymAltKChar.lean — T46 shared library: dimensions, functional equations and power-sum characters of
  exterior and symmetric squares.
    C_self, mc_C      C(k, k) = 1;  mc (n+1) k = C(n+k, k)   (multiset coefficient of lib/EsymSymPowDim)
    dim_qbin          ln Lambda^(k+1) Sym^(n+k) = ln Sym^(k+1) Sym^n
    alt2_tensor_fe    functional equation of Lambda^2 (A ⊗ B) for paired A, A' and B, B'
    altk_selfdual_fe  L paired with its reverse ⇒ e_i(Lambda^k L) det(Lambda^k L) = (c^k)^i e_r(Lambda^k L)
    pj, e1_tr, sq_pow     p_j L = tr of j-th powers;  e_1 = tr;  squares of j-th powers are 2j-th powers
    pj_alt2           p_j(L)^2 = p_(2j)(L) + 2 p_j(Lambda^2 L)
    pj_sym2           2 p_j(Sym^2 L) = p_j(L)^2 + p_(2j)(L)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKPow
import lib.EsymAltKFE
import lib.EsymAltKSym
import lib.EsymSqTrace
import lib.EsymSymPowDim

namespace LibEsymAltKChar
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymSymPow LibEsymSymPowH LibEsymAltK LibEsymSymDet LibBinom
  LibEsymProdL LibEsymSym2Alt2 LibEsymDual LibEsymSymPowDim

theorem C_self : ∀ k : Nat, C k k = 1
  | 0 => rfl
  | k + 1 => by
    show C k k + C k (k + 1) = 1
    rw [C_self k, show k + 1 = k + 1 + 0 from rfl, C_gt]

theorem mc_zero : ∀ n : Nat, mc n 0 = 1
  | 0 => rfl
  | n + 1 => mc_zero n

theorem mc_C_succ (n : Nat) (ih : ∀ k, mc (n + 1) k = C (n + k) k) : ∀ k, mc (n + 1 + 1) k = C (n + 1 + k) k
  | 0 => by rw [mc_zero, C_zero_right]
  | k + 1 => by
    show mc (n + 1 + 1) k + mc (n + 1) (k + 1) = C (n + 1 + k) k + C (n + 1 + k) (k + 1)
    rw [mc_C_succ n ih k, ih (k + 1), show n + (k + 1) = n + 1 + k from by lib_nat]

theorem mc_C : ∀ n k : Nat, mc (n + 1) k = C (n + k) k
  | 0 => fun k => by rw [mc_one, show 0 + k = k from by lib_nat, C_self]
  | n + 1 => mc_C_succ n (mc_C n)

section
variable {V : Type} (K : CRing V)

theorem dim_qbin (a b : V) (n k : Nat) :
    ln (altk K (rts K a b (n + k) 0) (k + 1)) = ln (symk K (rts K a b n 0) (k + 1)) := by
  rw [LibEsymAltKLen.ln_altk, ln_rts, ln_symk, ln_rts, mc_C]
  rfl

/-- **Functional equation of Lambda^2 of a tensor product.** -/
theorem alt2_tensor_fe (c e : V) (A A' B B' : List V) (ha : paired K c A A') (hb : paired K e B B') (i r : Nat)
    (h : C (ln (prodList K A B)) 2 = i + r) :
    K.mul (esym K (altk K (prodList K A' B') 2) i) (LibNewtonLast.pr K (altk K (prodList K A B) 2))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul c e) 2) i) (esym K (altk K (prodList K A B) 2) r) :=
  LibEsymAltKFE.altk_fe K _ _ _ 2 i r h (LibEsymProdFE.paired_prod K c e A A' B B' ha hb)

/-- **Self-dual root lists: the functional equation of Lambda^k is self-dual.** -/
theorem altk_selfdual_fe (c : V) (L : List V) (hp : paired K c L (LibEsymRevL.rv L)) (k i r : Nat)
    (h : C (ln L) k = i + r) :
    K.mul (esym K (altk K L k) i) (LibNewtonLast.pr K (altk K L k))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K c k) i) (esym K (altk K L k) r) := by
  rw [← LibSymPerm.esym_perm K (LibEsymAltKPerm.altk_perm K (LibEsymAltKSym.rv_perm L) k) i]
  exact LibEsymAltKFE.altk_fe K _ _ _ k i r h hp

def pj (L : List V) (j : Nat) : V := tr K (L.map (fun x => LibTlatUpPow.pw K x j))

theorem e1_tr : ∀ L : List V, esym K L 1 = tr K L
  | [] => rfl
  | x :: L => by
    show K.add (esym K L 1) (K.mul x (esym K L 0)) = K.add x (tr K L)
    rw [e1_tr L, show esym K L 0 = K.one from by cases L <;> rfl]; lib_ring

theorem sq_pow (j : Nat) : ∀ L : List V,
    LibEsymSqTrace.sqL K (L.map (fun x => LibTlatUpPow.pw K x j)) = L.map (fun x => LibTlatUpPow.pw K x (j + j))
  | [] => rfl
  | x :: L => by
    show K.mul (LibTlatUpPow.pw K x j) (LibTlatUpPow.pw K x j) :: _ = LibTlatUpPow.pw K x (j + j) :: _
    rw [sq_pow j L, pw_add]

theorem pw_hom (j : Nat) : ∀ x y : V,
    LibTlatUpPow.pw K (K.mul x y) j = K.mul (LibTlatUpPow.pw K x j) (LibTlatUpPow.pw K y j) :=
  fun x y => pw_mul K x y j

/-- **Power sums of the exterior square: p_j(L)^2 = p_(2j)(L) + 2 p_j(Lambda^2 L).** -/
theorem pj_alt2 (L : List V) (j : Nat) :
    K.mul (pj K L j) (pj K L j) = K.add (pj K L (j + j)) (K.add (pj K (altk K L 2) j) (pj K (altk K L 2) j)) := by
  have h := LibEsymSqTrace.sq_trace K (L.map (fun x => LibTlatUpPow.pw K x j))
  have ha : esym K (alt2L K (L.map (fun x => LibTlatUpPow.pw K x j))) 1 = pj K (altk K L 2) j := by
    rw [← LibSymPerm.esym_perm K (altk_two K _) 1,
      LibEsymAltKPow.altk_hom K _ (pw_hom K j) (LibEsymAltKPow.pw_one K j), e1_tr]
    rfl
  rw [sq_pow, ha, e1_tr, e1_tr] at h
  exact h

/-- **Power sums of the symmetric square: 2 p_j(Sym^2 L) = p_j(L)^2 + p_(2j)(L).** -/
theorem pj_sym2 (L : List V) (j : Nat) :
    K.add (pj K (symk K L 2) j) (pj K (symk K L 2) j) = K.add (K.mul (pj K L j) (pj K L j)) (pj K L (j + j)) := by
  have hs : pj K (symk K L 2) j = K.add (pj K L (j + j)) (pj K (altk K L 2) j) := by
    show tr K ((symk K L 2).map (fun x => LibTlatUpPow.pw K x j)) = _
    rw [← LibEsymAltKPow.symk_hom K _ (pw_hom K j) (LibEsymAltKPow.pw_one K j),
      LibEsymSymPowTr.tr_perm K (symk_two K _), ← e1_tr, LibEsymSqTrace.sym2_trace, sq_pow,
      ← LibSymPerm.esym_perm K (altk_two K _) 1,
      LibEsymAltKPow.altk_hom K _ (pw_hom K j) (LibEsymAltKPow.pw_one K j), e1_tr, e1_tr]
    rfl
  rw [hs, pj_alt2]
  lib_ring
end

end LibEsymAltKChar

#print axioms LibEsymAltKChar.C_self
#print axioms LibEsymAltKChar.mc_zero
#print axioms LibEsymAltKChar.mc_C_succ
#print axioms LibEsymAltKChar.mc_C
#print axioms LibEsymAltKChar.dim_qbin
#print axioms LibEsymAltKChar.alt2_tensor_fe
#print axioms LibEsymAltKChar.altk_selfdual_fe
#print axioms LibEsymAltKChar.e1_tr
#print axioms LibEsymAltKChar.sq_pow
#print axioms LibEsymAltKChar.pw_hom
#print axioms LibEsymAltKChar.pj_alt2
#print axioms LibEsymAltKChar.pj_sym2
