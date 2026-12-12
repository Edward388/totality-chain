/-
  lang/HenselCompat — the levels of the degree-preserving Hensel lifting (lang/HenselDegSeq) are compatible
  (TowerExists step T2, strong Hensel): for j ≥ 0 and every coefficient index i,
      coef (g1 at level k + j) i = coef (g1 at level k) i + m^(k+1) c        for some c,
  so each coefficient of the first factor is a coherent sequence modulo m^(k+1), k = 0, 1, 2, …, i.e. the
  first factor converges m-adically, with fixed degree r and leading coefficient 1.
    pw_add          m^(a+b) = m^a m^b
    step_cong       one step changes a coefficient by a multiple of m^(k+1)
    compat          the statement above
    exists_add      k ≤ n ⇒ n = k + j
    compat_levels   for k ≤ n, level n agrees with level k modulo m^(k+1)
  Lean 4 core plus lang/HenselDegSeq; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselDegSeq

namespace HenselCompat

open DetChain LibRing
open Found.Mot57 (coef)
open Found.Mot58 (addR scal coef_add coef_scal)
open Found.Mot60 (ZTest)
open HenselDegSeq (DSt dSeq rhoOf dSeq_g1)

section
variable {R : Type} (K : CRing R)

/-- m^(a+b) = m^a m^b. -/
theorem pw_add (m : R) (a : Nat) : ∀ b : Nat, pw K m (a + b) = K.mul (pw K m a) (pw K m b)
  | 0 => by
    show pw K m a = K.mul (pw K m a) K.one
    lib_ring
  | b + 1 => by
    show K.mul (pw K m (a + b)) m = K.mul (pw K m a) (K.mul (pw K m b) m)
    rw [pw_add m a b]
    lib_ring

/-- x + P (c + P' c') with P' = P Q is x + P (c + Q c'). -/
theorem alg_acc (x c c' P Q : R) :
    K.add (K.add x (K.mul P c)) (K.mul (K.mul P Q) c') = K.add x (K.mul P (K.add c (K.mul Q c'))) := by
  lib_ring

end

section
variable {R : Type} (K : CRing R) (Z : ZTest K) (g a b : List R) (m H : R) (r : Nat)

/-- one step changes a coefficient of the first factor by m^(k+1) times a coefficient of ρ_k. -/
theorem step_cong (S0 : DSt K Z g a b m H r 0) (k i : Nat) :
    coef K (dSeq S0 (k + 1)).g1 i
      = K.add (coef K (dSeq S0 k).g1 i) (K.mul (pw K m (k + 1)) (coef K (rhoOf (dSeq S0 k)) i)) := by
  rw [dSeq_g1, coef_add, coef_scal]

/-- **compatibility of the levels**: level k + j agrees with level k modulo m^(k+1), coefficientwise. -/
theorem compat (S0 : DSt K Z g a b m H r 0) (k : Nat) : ∀ (j i : Nat),
    Exists fun c : R => coef K (dSeq S0 (k + j)).g1 i = K.add (coef K (dSeq S0 k).g1 i) (K.mul (pw K m (k + 1)) c)
  | 0, i => ⟨K.zero, by
      show coef K (dSeq S0 k).g1 i = K.add (coef K (dSeq S0 k).g1 i) (K.mul (pw K m (k + 1)) K.zero)
      lib_ring⟩
  | j + 1, i =>
    match compat S0 k j i with
    | ⟨c, hc⟩ => ⟨K.add c (K.mul (pw K m j) (coef K (rhoOf (dSeq S0 (k + j))) i)), by
        show coef K (dSeq S0 (k + j + 1)).g1 i = _
        have e : k + j + 1 = (k + 1) + j := (Nat.succ_add k j).symm
        rw [step_cong K Z g a b m H r S0 (k + j) i, hc, e, pw_add K m (k + 1) j]
        exact alg_acc K _ _ _ _ _⟩

/-- k ≤ n gives n = k + j. -/
theorem exists_add {k : Nat} : ∀ {n : Nat}, k ≤ n → Exists fun j : Nat => n = k + j
  | _, Nat.le.refl => ⟨0, rfl⟩
  | _, Nat.le.step h =>
    match exists_add h with
    | ⟨j, hj⟩ => ⟨j + 1, by rw [hj]; rfl⟩

/-- for k ≤ n, level n agrees with level k modulo m^(k+1). -/
theorem compat_levels (S0 : DSt K Z g a b m H r 0) (k n : Nat) (h : k ≤ n) (i : Nat) :
    Exists fun c : R => coef K (dSeq S0 n).g1 i = K.add (coef K (dSeq S0 k).g1 i) (K.mul (pw K m (k + 1)) c) :=
  match exists_add h with
  | ⟨j, hj⟩ => by
    rw [hj]
    exact compat K Z g a b m H r S0 k j i

end

end HenselCompat

#print axioms HenselCompat.pw_add
#print axioms HenselCompat.alg_acc
#print axioms HenselCompat.step_cong
#print axioms HenselCompat.compat
#print axioms HenselCompat.exists_add
#print axioms HenselCompat.compat_levels
