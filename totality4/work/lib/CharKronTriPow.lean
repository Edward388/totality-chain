/-
  lib/CharKronTriPow.lean — T46 shared library, cycle 753 (G654): coefficients of powers of the Kronecker product of two upper triangular matrices.

    msk n T e       T^e masked with 0 below the diagonal (upper triangular at every index)
    msk_eq          within the size, msk = T^e
    c_kron_tri_pow  T, U upper triangular (within the size) ⇒ c_k(fl(T⊗U)^e) = e_k((T_ii U_jj)^e)   (any n, m, k, e)
  Lean 4 core only, no axioms.
-/
import lib.CharShiftDiag
import lib.KronCoef
import lib.KronPowFlat

namespace LibCharKronTriPow
open DetChain LibRing LibSum LibDet LibMat LibKron LibKronDetGen LibDivModOwn LibCharTriPow

variable {R : Type} (K : CRing R)

def msk (n : Nat) (T : Nat → Nat → R) (e : Nat) : Nat → Nat → R :=
  fun s t => cond (Nat.blt t s) K.zero (mpow (toSemi K) n T e s t)

theorem msk_eq (n : Nat) (T : Nat → Nat → R) (e : Nat) (hT : ∀ i j, j < i → i < n → T i j = K.zero)
    (s t : Nat) (hs : s < n) : mpow (toSemi K) n T e s t = msk K n T e s t := by
  cases Nat.decLt t s with
  | isTrue h => rw [(LibTriPow.tri_pow K n T hT e).1 s t h hs]; show K.zero = cond (Nat.blt t s) _ _; rw [blt_true t s h]; rfl
  | isFalse h => show _ = cond (Nat.blt t s) _ _; rw [blt_false t s h]; rfl

theorem msk_low (n : Nat) (T : Nat → Nat → R) (e : Nat) (s t : Nat) (h : t < s) : msk K n T e s t = K.zero := by
  show cond (Nat.blt t s) _ _ = _; rw [blt_true t s h]; rfl

theorem msk_diag (n : Nat) (T : Nat → Nat → R) (e : Nat) (s : Nat) : msk K n T e s s = mpow (toSemi K) n T e s s := by
  show cond (Nat.blt s s) _ _ = _; rw [blt_false s s (Nat.lt_irrefl s)]; rfl

/-- **Upper triangular T, U: c_k((T⊗U)^e) = e_k((T_ii U_jj)^e).** -/
theorem c_kron_tri_pow (n' m' k e : Nat) (T U : Nat → Nat → R)
    (hT : ∀ i j, j < i → i < n' + 1 → T i j = K.zero) (hU : ∀ i j, j < i → i < m' + 1 → U i j = K.zero) :
    LibCharPolyC.c K k ((m' + 1) * (n' + 1)) (mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K T U)) e)
      = LibTriCoefAll.esym K ((m' + 1) * (n' + 1)) k
          (fun p => K.mul (pw K (T (dm (m' + 1) p).1 (dm (m' + 1) p).1) e) (pw K (U (dm (m' + 1) p).2 (dm (m' + 1) p).2) e)) := by
  have hc := LibKronCoef.c_kron_tri K k (n' + 1) m' (msk K (n' + 1) T e) (msk K (m' + 1) U e)
    (msk_low K (n' + 1) T e) (msk_low K (m' + 1) U e)
  rw [Nat.mul_comm (n' + 1) (m' + 1)] at hc
  refine Eq.trans (LibCharDiagz.c_ext_all K k _ (mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K T U)) e) (fl (m' + 1) (kron K (msk K (n' + 1) T e) (msk K (m' + 1) U e))) (fun p q hp hq => by
    have ⟨hp1, hp2⟩ := LibKronSim.rng2 n' m' p hp
    have ⟨hq1, hq2⟩ := LibKronSim.rng2 n' m' q hq
    refine Eq.trans (LibKronPowFlat.fl_pow K n' m' (kron K T U) e p q hp hq) ?_
    refine Eq.trans (ppow_kron K (n' + 1) (m' + 1) T U e _ _ _ _ hq1 hq2) ?_
    show K.mul (mpow (toSemi K) (n' + 1) T e (dm (m' + 1) p).1 (dm (m' + 1) q).1) (mpow (toSemi K) (m' + 1) U e (dm (m' + 1) p).2 (dm (m' + 1) q).2)
      = K.mul (msk K (n' + 1) T e (dm (m' + 1) p).1 (dm (m' + 1) q).1) (msk K (m' + 1) U e (dm (m' + 1) p).2 (dm (m' + 1) q).2)
    rw [msk_eq K (n' + 1) T e hT _ _ hp1, msk_eq K (m' + 1) U e hU _ _ hp2])) (hc.trans ?_)
  apply esym_ext_lt; intro p hp
  have ⟨hp1, hp2⟩ := LibKronSim.rng2 n' m' p hp
  show K.mul (msk K (n' + 1) T e _ _) (msk K (m' + 1) U e _ _) = _
  rw [msk_diag, msk_diag, (LibTriPow.tri_pow K (n' + 1) T hT e).2 _ hp1, (LibTriPow.tri_pow K (m' + 1) U hU e).2 _ hp2]

end LibCharKronTriPow

#print axioms LibCharKronTriPow.c_kron_tri_pow

#print axioms LibCharKronTriPow.msk_eq
#print axioms LibCharKronTriPow.msk_low
#print axioms LibCharKronTriPow.msk_diag
