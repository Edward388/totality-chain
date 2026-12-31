/-
  lib/CharDsumDiag.lean — T46 shared library, cycle 750 (G657): coefficients of a direct sum of diagonalizable blocks.

    cat n α β      (α₀, …, α_{n−1}, β₀, β₁, …)
    dsum_dg        dg α ⊕ dg β = dg (cat n α β)   (within size n + m)
    c_dsum_diag    PQ = I, P'Q' = I, PAQ = dg α, P'BQ' = dg β ⇒ c_k(A ⊕ B) = e_k(α ++ β)   (any n, m, k)
  Lean 4 core only, no axioms.
-/
import lib.CharCGDiag

namespace LibCharDsumDiag
open DetChain LibRing LibSum LibDet LibMat LibCharTriPow

variable {R : Type} (K : CRing R)

def cat (n : Nat) (α β : Nat → R) : Nat → R := fun i => cond (Nat.blt i n) (α i) (β (i - n))

theorem sub_add_c : ∀ n p : Nat, n ≤ p → p - n + n = p
  | 0, _, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, p + 1, h => by
    rw [Nat.succ_sub_succ]
    exact congrArg Nat.succ (sub_add_c n p (Nat.le_of_succ_le_succ h))

theorem lt_sub (m : Nat) : ∀ n p : Nat, n ≤ p → p < n + m → p - n < m
  | 0, p, _, h => by rw [Nat.zero_add] at h; exact h
  | n + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero n)
  | n + 1, p + 1, h, hp => by
    rw [Nat.succ_sub_succ]
    rw [Nat.succ_add] at hp
    exact lt_sub m n p (Nat.le_of_succ_le_succ h) (Nat.lt_of_succ_lt_succ hp)

theorem idM_ne (p q : Nat) (h : p ≠ q) : idM K p q = K.zero := by
  show LibLegSum.indK (toSemi K) (decide (p = q)) = K.zero; rw [decide_eq_false h]; rfl

theorem dsum_dg (n m : Nat) (α β : Nat → R) (p q : Nat) (hp : p < n + m) (hq : q < n + m) :
    LibEulerSum.dsum K (LibCircDet.dg K α) (LibCircDet.dg K β) n p q = LibCircDet.dg K (cat n α β) p q := by
  show cond (Nat.blt p n) (cond (Nat.blt q n) (LibCircDet.dg K α p q) K.zero) (cond (Nat.blt q n) K.zero (LibCircDet.dg K β (p - n) (q - n)))
    = K.mul (cond (Nat.blt q n) (α q) (β (q - n))) (idM K p q)
  cases Nat.decLt p n with
  | isTrue hpn =>
    cases Nat.decLt q n with
    | isTrue hqn => rw [blt_true p n hpn, blt_true q n hqn]; rfl
    | isFalse hqn =>
      rw [blt_true p n hpn, blt_false q n hqn, idM_ne K p q (fun e => hqn (e ▸ hpn))]
      show K.zero = K.mul (β (q - n)) K.zero; generalize β (q - n) = b; lib_ring
  | isFalse hpn =>
    cases Nat.decLt q n with
    | isTrue hqn =>
      rw [blt_false p n hpn, blt_true q n hqn, idM_ne K p q (fun e => hpn (e ▸ hqn))]
      show K.zero = K.mul (α q) K.zero; generalize α q = a; lib_ring
    | isFalse hqn =>
      rw [blt_false p n hpn, blt_false q n hqn]
      show K.mul (β (q - n)) (idM K (p - n) (q - n)) = K.mul (β (q - n)) (idM K p q)
      cases Nat.decEq p q with
      | isTrue e =>
        subst e
        show K.mul _ (LibLegSum.indK (toSemi K) (decide (p - n = p - n))) = K.mul _ (LibLegSum.indK (toSemi K) (decide (p = p)))
        rw [decide_eq_true rfl, decide_eq_true rfl]
      | isFalse e =>
        rw [idM_ne K p q e, idM_ne K (p - n) (q - n) (fun h => e (by
          rw [← sub_add_c n p (Nat.le_of_not_lt hpn), ← sub_add_c n q (Nat.le_of_not_lt hqn), h]))]

/-- **Direct sum of diagonalizable blocks: c_k(A ⊕ B) = e_k(α ++ β).** -/
theorem c_dsum_diag (n m k : Nat) (A P Q B P' Q' : LibMat.Mat R) (α β : Nat → R)
    (hPQ : ∀ i j, i < n → j < n → LibMat.mmul (toSemi K) n P Q i j = idM K i j)
    (hPQ' : ∀ i j, i < m → j < m → LibMat.mmul (toSemi K) m P' Q' i j = idM K i j)
    (hD : ∀ i j, i < n → j < n → LibMat.mmul (toSemi K) n (LibMat.mmul (toSemi K) n P A) Q i j = LibCircDet.dg K α i j)
    (hD' : ∀ i j, i < m → j < m → LibMat.mmul (toSemi K) m (LibMat.mmul (toSemi K) m P' B) Q' i j = LibCircDet.dg K β i j) :
    LibCharPolyC.c K k (n + m) (LibEulerSum.dsum K A B n) = LibTriCoefAll.esym K (n + m) k (cat n α β) := by
  rw [← LibCharCGSim.c_dsum_sim K n m k A P Q B P' Q' hPQ hPQ', ← LibCharKronDiag.c_cdg K k _ (cat n α β)]
  apply LibCharDiagz.c_ext_all; intro p q hp hq
  refine Eq.trans ?_ (dsum_dg K n m α β p q hp hq)
  show cond (Nat.blt p n) (cond (Nat.blt q n) _ K.zero) (cond (Nat.blt q n) K.zero _)
    = cond (Nat.blt p n) (cond (Nat.blt q n) _ K.zero) (cond (Nat.blt q n) K.zero _)
  cases Nat.decLt p n with
  | isTrue hpn =>
    cases Nat.decLt q n with
    | isTrue hqn => rw [blt_true p n hpn, blt_true q n hqn]; exact hD p q hpn hqn
    | isFalse hqn => rw [blt_true p n hpn, blt_false q n hqn]; rfl
  | isFalse hpn =>
    cases Nat.decLt q n with
    | isTrue hqn => rw [blt_false p n hpn, blt_true q n hqn]; rfl
    | isFalse hqn =>
      rw [blt_false p n hpn, blt_false q n hqn]
      have hp' : p - n < m := lt_sub m n p (Nat.le_of_not_lt hpn) hp
      have hq' : q - n < m := lt_sub m n q (Nat.le_of_not_lt hqn) hq
      exact hD' _ _ hp' hq'

end LibCharDsumDiag

#print axioms LibCharDsumDiag.dsum_dg
#print axioms LibCharDsumDiag.c_dsum_diag

#print axioms LibCharDsumDiag.sub_add_c
#print axioms LibCharDsumDiag.lt_sub
#print axioms LibCharDsumDiag.idM_ne
