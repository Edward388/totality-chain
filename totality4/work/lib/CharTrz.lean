/-
  lib/CharTrz.lean — T46 shared library, cycle 759 (G668–G671): Newton identities, power traces and Kronecker coefficients for triangularizable matrices.

  Hypothesis: PQ = I (n×n), T := PAQ upper triangular within size (t_i = T_ii).
    mk, mk_eq, mk_low, mk_diag   upper-triangular masking
    tr_pow_trz      tr(A^m) = Σ t_i^m
    newton_trz      Σ_{i+j=k} q_i(A) c_j(A) = k·c_k(A)   (q_i = (−1)^{i−1} tr A^i; any k, n)
    c_kron_trz      c_k(fl(A⊗B)) = e_k(t_i u_j)            (B also triangularizable, any n, m)
    c_kron_pow_trz  c_k(fl(A⊗B)^e) = e_k((t_i u_j)^e)
  Lean 4 core only, no axioms.
-/
import lib.CharTriSymKron
import lib.NewtonTriAll

namespace LibCharTrz
open DetChain LibRing LibSum LibDet LibMat LibKron LibKronDetGen LibDivModOwn LibCharTriPow

variable {R : Type} (K : CRing R)

def mk (Z : Nat → Nat → R) : Nat → Nat → R := fun s t => cond (Nat.blt t s) K.zero (Z s t)

theorem mk_eq (N : Nat) (Z : Nat → Nat → R) (hZ : ∀ i j, j < i → i < N → Z i j = K.zero) (s t : Nat) (hs : s < N) :
    Z s t = mk K Z s t := by
  cases Nat.decLt t s with
  | isTrue h => rw [hZ s t h hs]; show K.zero = cond (Nat.blt t s) _ _; rw [blt_true t s h]; rfl
  | isFalse h => show _ = cond (Nat.blt t s) _ _; rw [blt_false t s h]; rfl

theorem mk_low (Z : Nat → Nat → R) (s t : Nat) (h : t < s) : mk K Z s t = K.zero := by
  show cond (Nat.blt t s) _ _ = _; rw [blt_true t s h]; rfl

theorem mk_diag (Z : Nat → Nat → R) (s : Nat) : mk K Z s s = Z s s := by
  show cond (Nat.blt s s) _ _ = _; rw [blt_false s s (Nat.lt_irrefl s)]; rfl

abbrev cj (n : Nat) (P A Q : Nat → Nat → R) : Nat → Nat → R := mmul (toSemi K) n (mmul (toSemi K) n P A) Q

/-- tr(A^m) = tr((PAQ)^m). -/
theorem tr_pow_sim (n m : Nat) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j) :
    trace (toSemi K) n (mpow (toSemi K) n A m) = trace (toSemi K) n (mpow (toSemi K) n (cj K n P A Q) m) := by
  have hQP := LibCharPowDiag.qp_of_pq K n P Q hPQ
  refine (LibTracePowSim.tr_conj K n P (mpow (toSemi K) n A m) Q hQP).symm.trans ?_
  exact sum_ext_mem (toSemi K) _ _ _ (fun i hi =>
    (LibTracePowSim.pow_conj K n P A Q hPQ hQP m i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi)).symm)

/-- **tr(A^m) = Σ t_i^m.** -/
theorem tr_pow_trz (n m : Nat) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hT : ∀ i j, j < i → i < n → cj K n P A Q i j = K.zero) :
    trace (toSemi K) n (mpow (toSemi K) n A m) = sum (toSemi K) (fun i => pw K (cj K n P A Q i i) m) (rng n) := by
  rw [tr_pow_sim K n m A P Q hPQ]
  exact sum_ext_mem (toSemi K) _ _ _ (fun i hi => (LibTriPow.tri_pow K n _ hT m).2 i (LibBinom.mem_rng hi))

/-- **Newton identities for triangularizable matrices.** -/
theorem newton_trz (k n : Nat) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hT : ∀ i j, j < i → i < n → cj K n P A Q i j = K.zero) :
    LibNewton.cv K (LibNewtonTriAll.qT K n A) (fun j => LibCharPolyC.c K j n A) k
      = K.mul (castN K k) (LibCharPolyC.c K k n A) := by
  have hM : ∀ s t, s < n → t < n → cj K n P A Q s t = mk K (cj K n P A Q) s t := fun s t hs _ => mk_eq K n _ hT s t hs
  have hc : ∀ j, LibCharPolyC.c K j n A = LibCharPolyC.c K j n (mk K (cj K n P A Q)) := fun j =>
    (LibCharSim.c_sim K n j P Q A hPQ).symm.trans (LibCharDiagz.c_ext_all K j n _ _ hM)
  have hq : ∀ i, LibNewtonTriAll.qT K n A i = LibNewtonTriAll.qT K n (mk K (cj K n P A Q)) i := fun i => by
    cases i with
    | zero => rfl
    | succ i =>
      show K.mul (sg K i) (trace (toSemi K) n (mpow (toSemi K) n A (i + 1)))
        = K.mul (sg K i) (trace (toSemi K) n (mpow (toSemi K) n (mk K (cj K n P A Q)) (i + 1)))
      rw [tr_pow_sim K n (i + 1) A P Q hPQ]
      exact congrArg (K.mul (sg K i)) (sum_ext_mem (toSemi K) _ _ _ (fun s hs =>
        LibTracePowSim.mpow_congr K n _ _ hM (i + 1) s s (LibBinom.mem_rng hs) (LibBinom.mem_rng hs)))
  rw [LibNewton.cv_ext K k _ _ _ _ hq hc, hc k]
  exact LibNewtonTriAll.newton_tri K k n _ (mk_low K _)

/-- **Triangularizable A, B: c_k(A⊗B) = e_k(t_i u_j).** -/
theorem c_kron_trz (n' m' k : Nat) (A P Q B P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < n' + 1 → j < n' + 1 → mmul (toSemi K) (n' + 1) P Q i j = idM K i j)
    (hT : ∀ i j, j < i → i < n' + 1 → cj K (n' + 1) P A Q i j = K.zero)
    (hPQ' : ∀ i j, i < m' + 1 → j < m' + 1 → mmul (toSemi K) (m' + 1) P' Q' i j = idM K i j)
    (hU : ∀ i j, j < i → i < m' + 1 → cj K (m' + 1) P' B Q' i j = K.zero) :
    LibCharPolyC.c K k ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B))
      = LibTriCoefAll.esym K ((m' + 1) * (n' + 1)) k
          (LibRSDiag.γ K (m' + 1) (fun i => cj K (n' + 1) P A Q i i) (fun j => cj K (m' + 1) P' B Q' j j)) :=
  (LibCharKron.c_kron_sim K n' m' k A P Q B P' Q' hPQ hPQ').symm.trans
    (LibCharTriSymKron.c_kron_tri_lt K n' m' k _ _ _ _ hT hU (fun _ _ => rfl) (fun _ _ => rfl))

/-- **Triangularizable A, B: c_k((A⊗B)^e) = e_k((t_i u_j)^e).** -/
theorem c_kron_pow_trz (n' m' k e : Nat) (A P Q B P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < n' + 1 → j < n' + 1 → mmul (toSemi K) (n' + 1) P Q i j = idM K i j)
    (hT : ∀ i j, j < i → i < n' + 1 → cj K (n' + 1) P A Q i j = K.zero)
    (hPQ' : ∀ i j, i < m' + 1 → j < m' + 1 → mmul (toSemi K) (m' + 1) P' Q' i j = idM K i j)
    (hU : ∀ i j, j < i → i < m' + 1 → cj K (m' + 1) P' B Q' i j = K.zero) :
    LibCharPolyC.c K k ((m' + 1) * (n' + 1)) (mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) e)
      = LibTriCoefAll.esym K ((m' + 1) * (n' + 1)) k
          (LibRSDiag.γ K (m' + 1) (fun i => pw K (cj K (n' + 1) P A Q i i) e) (fun j => pw K (cj K (m' + 1) P' B Q' j j) e)) := by
  have hQP := LibCharPowDiag.qp_of_pq K _ P Q hPQ
  have hQP' := LibCharPowDiag.qp_of_pq K _ P' Q' hPQ'
  have hTe : ∀ i j, j < i → i < n' + 1 → cj K (n' + 1) P (mpow (toSemi K) (n' + 1) A e) Q i j = K.zero := fun i j h hi =>
    (LibTracePowSim.pow_conj K _ P A Q hPQ hQP e i j hi (Nat.lt_trans h hi)).symm.trans ((LibTriPow.tri_pow K _ _ hT e).1 i j h hi)
  have hUe : ∀ i j, j < i → i < m' + 1 → cj K (m' + 1) P' (mpow (toSemi K) (m' + 1) B e) Q' i j = K.zero := fun i j h hi =>
    (LibTracePowSim.pow_conj K _ P' B Q' hPQ' hQP' e i j hi (Nat.lt_trans h hi)).symm.trans ((LibTriPow.tri_pow K _ _ hU e).1 i j h hi)
  refine Eq.trans (LibCharDiagz.c_ext_all K k _ _ (fl (m' + 1) (kron K (mpow (toSemi K) (n' + 1) A e) (mpow (toSemi K) (m' + 1) B e)))
    (fun p q hp hq => by
      have ⟨hq1, hq2⟩ := LibKronSim.rng2 n' m' q hq
      exact (LibKronPowFlat.fl_pow K n' m' (kron K A B) e p q hp hq).trans (ppow_kron K (n' + 1) (m' + 1) A B e _ _ _ _ hq1 hq2))) ?_
  refine Eq.trans (c_kron_trz K n' m' k _ P Q _ P' Q' hPQ hTe hPQ' hUe) ?_
  apply esym_ext_lt; intro p hp
  have ⟨hp1, hp2⟩ := LibKronSim.rng2 n' m' p hp
  show K.mul (cj K _ P (mpow (toSemi K) _ A e) Q _ _) (cj K _ P' (mpow (toSemi K) _ B e) Q' _ _) = K.mul (pw K _ e) (pw K _ e)
  exact congr (congrArg K.mul ((LibTracePowSim.pow_conj K _ P A Q hPQ hQP e _ _ hp1 hp1).symm.trans ((LibTriPow.tri_pow K _ _ hT e).2 _ hp1)))
    ((LibTracePowSim.pow_conj K _ P' B Q' hPQ' hQP' e _ _ hp2 hp2).symm.trans ((LibTriPow.tri_pow K _ _ hU e).2 _ hp2))

end LibCharTrz

#print axioms LibCharTrz.tr_pow_trz
#print axioms LibCharTrz.newton_trz
#print axioms LibCharTrz.c_kron_trz
#print axioms LibCharTrz.c_kron_pow_trz

#print axioms LibCharTrz.mk_eq
#print axioms LibCharTrz.mk_low
#print axioms LibCharTrz.mk_diag
#print axioms LibCharTrz.tr_pow_sim
