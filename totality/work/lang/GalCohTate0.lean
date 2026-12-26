/-
  lang/GalCohTate0 — LGL Shimura step, piece E4 (Shapiro's lemma in degree zero for a cyclic group). On the induced
  module R^(N+1) with the cyclic shift F (lang/GalCohInd.Fsh), let e_k = c at position k. Then F e_k = e_(k+1) for
  k < N (shift_e), so F^k e_0 = e_k for k ≤ N (Fit_e), and the norm Nm = Σ_(k≤N) F^k sends e_0 to the constant
  vector c:
      (Nm e_0)_i = c   for i ≤ N                                                     (tate0)
  i.e. every F-invariant vector of the induced module is a norm, so the Tate group Ĥ^0 = M^F / Nm M vanishes
  (with lang/GalCohInd: the cohomology of induced modules vanishes in degrees 0 and 1).
    e, Fit, Nm, e_lt, S_shift, sum_e, Fsh_ext, shift_e, Fit_e, tate0
  Lean 4 core plus lang/GalCohInd and lang/CechH2N; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohInd
import lang.CechH2N

namespace GalCohTate0

open DetChain LibRing CechH1N GalCohInd

section
variable {R : Type} (K : CRing R)

/-- the vector with c at position k and 0 elsewhere. -/
def e (c : R) : Nat → Nat → R
  | 0, 0 => c
  | 0, _ + 1 => K.zero
  | _ + 1, 0 => K.zero
  | k + 1, i + 1 => e c k i

/-- iterates of the shift. -/
def Fit (N : Nat) (x : Nat → R) : Nat → Nat → R
  | 0 => x
  | k + 1 => Fsh N (Fit N x k)

/-- the norm Σ_(k≤N) F^k. -/
def Nm (N : Nat) (x : Nat → R) (i : Nat) : R := S K (fun k => Fit N x k i) (N + 1)

theorem e_lt (c : R) : ∀ k i, k < i → e K c k i = K.zero
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i + 1, h => e_lt c k i (Nat.lt_of_succ_lt_succ h)

theorem S_shift (g : Nat → R) : ∀ r, S K g (r + 1) = K.add (g 0) (S K (fun k => g (k + 1)) r)
  | 0 => by
    show K.add K.zero (g 0) = K.add (g 0) K.zero
    lib_ring
  | r + 1 => by
    show K.add (S K g (r + 1)) (g (r + 1)) = K.add (g 0) (K.add (S K (fun k => g (k + 1)) r) (g (r + 1)))
    rw [S_shift g r]
    lib_ring

theorem sum_e (c : R) : ∀ r i, i < r → S K (fun k => e K c k i) r = c
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | r + 1, 0, _ => by
    rw [S_shift K (fun k => e K c k 0) r]
    have z : S K (fun k => e K c (k + 1) 0) r = K.zero :=
      (S_ext K (fun k => e K c (k + 1) 0) (fun _ => K.zero) r (fun _ _ => rfl)).trans (CechH2N.S_zero K r)
    rw [z]
    show K.add c K.zero = c
    lib_ring
  | r + 1, i + 1, h => by
    rw [S_shift K (fun k => e K c k (i + 1)) r]
    have z : S K (fun k => e K c (k + 1) (i + 1)) r = c :=
      (S_ext K (fun k => e K c (k + 1) (i + 1)) (fun k => e K c k i) r (fun _ _ => rfl)).trans
        (sum_e c r i (Nat.lt_of_succ_lt_succ h))
    rw [z]
    show K.add K.zero c = c
    lib_ring

theorem Fsh_ext (N : Nat) (x y : Nat → R) (h : ∀ j, x j = y j) : ∀ i, Fsh N x i = Fsh N y i
  | 0 => h N
  | i + 1 => h i

theorem shift_e (c : R) (N k : Nat) (hk : k < N) : ∀ i, Fsh N (e K c k) i = e K c (k + 1) i
  | 0 => e_lt K c k N hk
  | _ + 1 => rfl

theorem Fit_e (c : R) (N : Nat) : ∀ k, k ≤ N → ∀ i, Fit N (e K c 0) k i = e K c k i
  | 0, _, _ => rfl
  | k + 1, h, i =>
    (Fsh_ext N (Fit N (e K c 0) k) (e K c k) (Fit_e c N k (Nat.le_of_succ_le h)) i).trans (shift_e K c N k h i)

/-- **the norm of e_0 is the constant vector c: invariants of an induced module are norms.** -/
theorem tate0 (c : R) (N i : Nat) (hi : i < N + 1) : Nm K N (e K c 0) i = c :=
  (S_ext K (fun k => Fit N (e K c 0) k i) (fun k => e K c k i) (N + 1)
    (fun k hk => Fit_e K c N k (Nat.le_of_lt_succ hk) i)).trans (sum_e K c (N + 1) i hi)

end

end GalCohTate0

#print axioms GalCohTate0.e
#print axioms GalCohTate0.Fit
#print axioms GalCohTate0.Nm
#print axioms GalCohTate0.e_lt
#print axioms GalCohTate0.S_shift
#print axioms GalCohTate0.sum_e
#print axioms GalCohTate0.Fsh_ext
#print axioms GalCohTate0.shift_e
#print axioms GalCohTate0.Fit_e
#print axioms GalCohTate0.tate0
