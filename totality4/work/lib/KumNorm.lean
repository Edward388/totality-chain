/-
  lib/KumNorm.lean — T46 shared library (G1567): the norm of R[x]/(x^r − c) and the domain property
  (the general-r form of a cubic Kummer extension argument; r = N + 1).
  Hypotheses (as in LibKumFrob): x ↦ x^Q additive on kumR, a^Q = a on R, Q = 1 + r·m, R has no zero divisors,
  w = c^m has w^r = 1 and w^k ≠ 1 for 1 ≤ k ≤ N.

    frob_iter      coeff (A^(Q^j)) k = ((w^k)^j)·coeff A k
    frob_period    A^(Q^r) = A
    fixed_scalar   B^Q = B ⇒ coeff B k = 0 for 1 ≤ k ≤ N
    gs, gs_rel     T = 1 + Q + … + Q^(r−1):  T·Q + 1 = T + Q^r
    nm_fixed       Nm(A) = A^T is Frobenius-fixed;  nm_scalar: Nm(A) = mono 0 b
    nm_zero        Nm(A) = 0 ⇒ A = 0     (A = A^(Q^r) = A^T · A^(rest))
    kum_nozd       NoZD (kumR N c)
    wr_of          c ≠ 0 ⇒ (c^m)^r = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KumFrob

namespace LibKumNorm
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob

variable {R : Type} (K : CRing R)

theorem pw_one : ∀ n, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by show K.mul (pw K K.one n) K.one = K.one; rw [pw_one n]; lib_ring

/-- T = 1 + Q + … + Q^(n−1) -/
def gs (Q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + Q * gs Q n

theorem gs_rel (Q : Nat) : ∀ n, gs Q n * Q + 1 = gs Q n + Q ^ n
  | 0 => by show 0 * Q + 1 = 0 + 1; lib_nat
  | n + 1 => by
    have ih := gs_rel Q n
    show (1 + Q * gs Q n) * Q + 1 = (1 + Q * gs Q n) + Q ^ n * Q
    have e : (1 + Q * gs Q n) * Q + 1 = Q * (gs Q n * Q + 1) + 1 := by lib_nat
    rw [e, ih]; lib_nat

def ss (q2 : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (q2 + 2) * ss q2 n + q2

theorem ss_rel (q2 : Nat) : ∀ n, gs (q2 + 2) n + (ss q2 n + 1) = (q2 + 2) ^ n
  | 0 => rfl
  | n + 1 => by
    have ih := ss_rel q2 n
    show (1 + (q2 + 2) * gs (q2 + 2) n) + ((q2 + 2) * ss q2 n + q2 + 1) = (q2 + 2) ^ n * (q2 + 2)
    rw [← ih]; lib_nat

theorem mono0_zero (N : Nat) (c : R) : mono K N 0 K.zero = (kumR K N c).zero :=
  build_ext N _ _ (fun k _ => by
    cases k with
    | zero => rfl
    | succ k => rfl)

section Norm
variable (N : Nat) (c : R) (hN : 1 ≤ N) (Q m : Nat) (hQ : Q = 1 + (N + 1) * m)
  (hadd : ∀ x y : TP R N, pw (kumR K N c) ((kumR K N c).add x y) Q = (kumR K N c).add (pw (kumR K N c) x Q) (pw (kumR K N c) y Q))
  (hF : ∀ a : R, pw K a Q = a)

include hN hQ hadd hF in
theorem frob_iter : ∀ (j : Nat) (A : TP R N) (k : Nat), k ≤ N →
    coeff K N (pw (kumR K N c) A (Q ^ j)) k = K.mul (pw K (pw K (pw K c m) k) j) (coeff K N A k)
  | 0, A, k, _ => by
    show coeff K N ((kumR K N c).mul (kumR K N c).one A) k = K.mul K.one (coeff K N A k)
    rw [(kumR K N c).one_mul, K.one_mul]
  | j + 1, A, k, hk => by
    rw [show Q ^ (j + 1) = Q ^ j * Q from rfl, LibEuler.pw_mul_r, frob_coeff K N c hN Q m hQ hadd hF _ k hk,
      frob_iter j A k hk]
    show _ = K.mul (K.mul (pw K (pw K (pw K c m) k) j) (pw K (pw K c m) k)) (coeff K N A k)
    lib_ring

variable (hwr : pw K (pw K c m) (N + 1) = K.one)

include hN hQ hadd hF hwr in
theorem frob_period (A : TP R N) : pw (kumR K N c) A (Q ^ (N + 1)) = A :=
  tp_ext K N _ _ (fun k hk => by
    rw [frob_iter K N c hN Q m hQ hadd hF (N + 1) A k hk, ← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hwr, pw_one]
    exact K.one_mul _)

variable (hK : NoZD K) (hw : ∀ k, 1 ≤ k → k ≤ N → pw K (pw K c m) k ≠ K.one)

include hN hQ hadd hF hK hw in
theorem fixed_scalar (B : TP R N) (hB : pw (kumR K N c) B Q = B) (k : Nat) (h1 : 1 ≤ k) (hk : k ≤ N) :
    coeff K N B k = K.zero := by
  have e := frob_coeff K N c hN Q m hQ hadd hF B k hk
  rw [hB] at e
  have z : K.mul (sub K (pw K (pw K c m) k) K.one) (coeff K N B k) = K.zero := by
    have e' : K.mul (sub K (pw K (pw K c m) k) K.one) (coeff K N B k)
        = sub K (K.mul (pw K (pw K c m) k) (coeff K N B k)) (coeff K N B k) := by lib_ring
    rw [e', ← e]; lib_ring
  cases hK _ _ z with
  | inl h =>
    exact absurd (show pw K (pw K c m) k = K.one by
      rw [show pw K (pw K c m) k = K.add (sub K (pw K (pw K c m) k) K.one) K.one by lib_ring, h]; lib_ring) (hw k h1 hk)
  | inr h => exact h

/-- the norm A^(1 + Q + … + Q^N) -/
def Nm (A : TP R N) : TP R N := pw (kumR K N c) A (gs Q (N + 1))

theorem T_eq : gs Q (N + 1) * Q = Q * gs Q N + Q ^ (N + 1) := by
  have h := gs_rel Q (N + 1)
  apply Nat.succ.inj
  show gs Q (N + 1) * Q + 1 = (Q * gs Q N + Q ^ (N + 1)) + 1
  rw [h]; show (1 + Q * gs Q N) + Q ^ (N + 1) = _; lib_nat

include hN hQ hadd hF hwr in
theorem nm_fixed (A : TP R N) : pw (kumR K N c) (Nm K N c Q A) Q = Nm K N c Q A := by
  unfold Nm
  rw [← LibEuler.pw_mul_r, T_eq, LibEuler.pw_add_r, frob_period K N c hN Q m hQ hadd hF hwr]
  show _ = pw (kumR K N c) A (1 + Q * gs Q N)
  rw [LibEuler.pw_add_r]
  show _ = (kumR K N c).mul ((kumR K N c).mul (kumR K N c).one A) _
  rw [(kumR K N c).one_mul, (kumR K N c).mul_comm]

include hN hQ hadd hF hwr hK hw in
theorem nm_scalar (A : TP R N) : Nm K N c Q A = mono K N 0 (coeff K N (Nm K N c Q A) 0) :=
  tp_ext K N _ _ (fun k hk => by
    rw [coeff_mono K _ (Nat.zero_le N) k]
    cases k with
    | zero => rfl
    | succ k => exact fixed_scalar K N c hN Q m hQ hadd hF hK hw _ (nm_fixed K N c hN Q m hQ hadd hF hwr A) (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk)

include hN hQ hadd hF hwr in
theorem nm_zero (q2 : Nat) (hq2 : Q = q2 + 2) (A : TP R N) (h : Nm K N c Q A = (kumR K N c).zero) : A = (kumR K N c).zero := by
  have e := frob_period K N c hN Q m hQ hadd hF hwr A
  have hs := ss_rel q2 (N + 1)
  rw [← hq2] at hs
  rw [← hs, LibEuler.pw_add_r] at e
  unfold Nm at h
  rw [h] at e
  rw [← e]
  generalize pw (kumR K N c) A (ss q2 (N + 1) + 1) = z
  lib_ring

theorem nm_mul (A B : TP R N) : Nm K N c Q ((kumR K N c).mul A B) = (kumR K N c).mul (Nm K N c Q A) (Nm K N c Q B) :=
  LibEuler.mul_pw_r _ A B _

theorem nm_zero_el : Nm K N c Q (kumR K N c).zero = (kumR K N c).zero := by
  unfold Nm
  rw [show gs Q (N + 1) = Q * gs Q N + 1 from Nat.add_comm _ _]
  show (kumR K N c).mul (pw (kumR K N c) (kumR K N c).zero (Q * gs Q N)) (kumR K N c).zero = (kumR K N c).zero
  generalize pw (kumR K N c) (kumR K N c).zero (Q * gs Q N) = z
  lib_ring

include hN hQ hadd hF hwr hK hw in
/-- **R[x]/(x^r − c) has no zero divisors.** -/
theorem kum_nozd (q2 : Nat) (hq2 : Q = q2 + 2) : NoZD (kumR K N c) := fun x y hxy => by
  have hn := nm_mul K N c Q x y
  rw [hxy, nm_zero_el, nm_scalar K N c hN Q m hQ hadd hF hwr hK hw x, nm_scalar K N c hN Q m hQ hadd hF hwr hK hw y,
    mono_mul K N c (j := 0) (k := 0) _ _ (Nat.zero_le N)] at hn
  have h0 := congrArg (fun z => coeff K N z 0) hn
  have hz : coeff K N (kumR K N c).zero 0 = K.zero := coeff_build K N (fun _ => K.zero) 0 (Nat.zero_le N)
  rw [hz, coeff_mono K _ (Nat.zero_le N)] at h0
  cases hK _ _ h0.symm with
  | inl h =>
    refine Or.inl (nm_zero K N c hN Q m hQ hadd hF hwr q2 hq2 x ?_)
    rw [nm_scalar K N c hN Q m hQ hadd hF hwr hK hw x, h]; exact mono0_zero K N c
  | inr h =>
    refine Or.inr (nm_zero K N c hN Q m hQ hadd hF hwr q2 hq2 y ?_)
    rw [nm_scalar K N c hN Q m hQ hadd hF hwr hK hw y, h]; exact mono0_zero K N c

end Norm

/-- c ≠ 0, c^Q = c, Q = 1 + r·m, no zero divisors ⇒ (c^m)^r = 1. -/
theorem wr_of (hK : NoZD K) (N Q m : Nat) (hQ : Q = 1 + (N + 1) * m) (c : R) (hc : c ≠ K.zero) (hF : pw K c Q = c) :
    pw K (pw K c m) (N + 1) = K.one := by
  rw [hQ, LibEuler.pw_add_r, Nat.mul_comm, LibEuler.pw_mul_r] at hF
  have z : K.mul c (sub K (pw K (pw K c m) (N + 1)) K.one) = K.zero := by
    have e : K.mul c (sub K (pw K (pw K c m) (N + 1)) K.one) = sub K (K.mul (pw K c 1) (pw K (pw K c m) (N + 1))) c := by
      show _ = sub K (K.mul (K.mul K.one c) _) c; lib_ring
    rw [e, hF]; lib_ring
  cases hK _ _ z with
  | inl h => exact absurd h hc
  | inr h => rw [show pw K (pw K c m) (N + 1) = K.add (sub K (pw K (pw K c m) (N + 1)) K.one) K.one by lib_ring, h]; lib_ring

end LibKumNorm

#print axioms LibKumNorm.gs_rel
#print axioms LibKumNorm.ss_rel
#print axioms LibKumNorm.frob_iter
#print axioms LibKumNorm.frob_period
#print axioms LibKumNorm.fixed_scalar
#print axioms LibKumNorm.nm_fixed
#print axioms LibKumNorm.nm_scalar
#print axioms LibKumNorm.nm_zero
#print axioms LibKumNorm.kum_nozd
#print axioms LibKumNorm.wr_of

#print axioms LibKumNorm.pw_one
#print axioms LibKumNorm.mono0_zero
#print axioms LibKumNorm.T_eq
#print axioms LibKumNorm.nm_mul
#print axioms LibKumNorm.nm_zero_el
