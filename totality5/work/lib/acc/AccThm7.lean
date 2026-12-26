/-
  lib/acc/AccThm7.lean — T46 shared library, P vs NP cell 5' (round 602, Yu ladder Y4l). Yu's Theorem 7 (v2) in full,
  over a constructive field of characteristic 3 with pairwise distinct scalars e (Gen F e): for every dimension
  n = m + 1, every number of variables N and every k,
  (A) ms_i(U) >= 4i - 2 + 2k  =>  every f of degree <= k with f u_1^2 ... u_n^2 = 0 lies in the ideal of span(U);
  (B) ms_i(U) >= 4i - 3 + 2k  =>  every f of degree <= 2n - 2 + k killed by span(U) is a multiple of u_1^2 ... u_n^2
  (thm7). The induction is the paper's: n = 1 from Theorem 5 (thm7_baseA, thm7_baseB), then for each n the chain
  B(n,0) -> A(n,0) -> B(n,1) -> A(n,1) -> ... (a_to_b, b_to_a), for all N at once (the dummy variable uses N + 1).
  Corollary (ps_ne_zero, Theorem 7 (A) with k = 0): if U is independent with ms_i(U) >= 4i - 2 then
  u_1^2 ... u_n^2 is not zero.
    baseA, baseB, step_k, thm7, one_ne_zero, ps_ne_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAtoB
namespace LibAccThm7
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR)
open LibAccTopDeg (degLe)
open LibAccALMTop (lin)
open LibAccThm5Lin (Fld)
open LibAccVecSp (InSp)
open LibAccEch2 (Indep)
open LibAccQG (PS)
open LibAccMS (MS IG ker_span thm7_baseA thm7_baseB)
open LibAccHiDeg (hi_any0 low_zero)
open LibAccAvoid (Gen)
open LibAccBtoA (AS BS b_to_a)
open LibAccAtoB (a_to_b)
open LibAccStep2 (hi_IG)

variable {R : Type} {K : CRing R}

theorem baseA (F : Fld K) (N k : Nat) : AS F N 0 k := by
  intro U hl hi hm f hf hz
  cases U with
  | nil => exact nomatch hl
  | cons u L =>
    cases L with
    | nil => exact thm7_baseA F N k u hi hm f hf hz
    | cons v L' => exact absurd (Nat.succ.inj hl) (fun h => nomatch h)

theorem baseB (F : Fld K) (N k : Nat) : BS F N 0 k := by
  intro U hl hi hm f hf hk
  have hf' : degLe K N f k := by
    have q : 2 * 0 + k = k := Nat.zero_add k
    rw [← q]; exact hf
  cases U with
  | nil => exact nomatch hl
  | cons u L =>
    cases L with
    | nil => exact thm7_baseB F N k u hi hm f hf' (ker_span N [u] f hk)
    | cons v L' => exact absurd (Nat.succ.inj hl) (fun h => nomatch h)

/-- The chain in k for dimension m + 2, given everything for dimension m + 1. -/
theorem step_k (F : Fld K) (h1 : F.dz K.one = false) (e : Nat → R) (he : Gen F e) (m : Nat)
    (hT : ∀ N k, AS F N m k ∧ BS F N m k) (N : Nat) : ∀ k, AS F N (m + 1) k ∧ BS F N (m + 1) k
  | 0 =>
    have hB : BS F N (m + 1) 0 := a_to_b F h1 N m 0 e he (hT N 2).2 (hT N 1).1 (hT (N + 1) 0).1 (fun _ h => nomatch h)
    ⟨b_to_a F h1 N m 0 hB (hT N 0).1, hB⟩
  | k + 1 =>
    have ih := step_k F h1 e he m hT N k
    have hB : BS F N (m + 1) (k + 1) := a_to_b F h1 N m (k + 1) e he (hT N (k + 3)).2 (hT N (k + 2)).1 (hT (N + 1) (k + 1)).1
      (fun _ h => (Nat.succ.inj h) ▸ ih.1)
    ⟨b_to_a F h1 N m (k + 1) hB (hT N (k + 1)).1, hB⟩

/-- **Yu's Theorem 7.** -/
theorem thm7 (F : Fld K) (h1 : F.dz K.one = false) (e : Nat → R) (he : Gen F e) : ∀ m N k, AS F N m k ∧ BS F N m k
  | 0, N, k => ⟨baseA F N k, baseB F N k⟩
  | m + 1, N, k => step_k F h1 e he m (fun N' k' => thm7 F h1 e he m N' k') N k

theorem one_ne_zero (F : Fld K) (h1 : F.dz K.one = false) : ∀ N, (sqR K N).one ≠ (sqR K N).zero
  | 0 => F.hnz K.one h1
  | N + 1 => fun h => one_ne_zero F h1 N (congrArg Prod.fst h)

/-- **Theorem 7 (A) with k = 0: the product of squares is not zero.** -/
theorem ps_ne_zero (F : Fld K) (h1 : F.dz K.one = false) (e : Nat → R) (he : Gen F e) (N m : Nat)
    (U : List (Nat → R)) (hl : U.length = m + 1) (hi : Indep K N U) (hm : MS F N (fun i => 4 * i - 2) U) :
    PS K N U ≠ (sqR K N).zero := by
  intro hz
  have hd1 : degLe K N (sqR K N).one 0 := by
    rw [LibAccALMTop.one_eq0]; exact LibAccALMTop.degLe_cst K K.one N
  have hA := (thm7 F h1 e he m N 0).1
  have hI := hA U hl hi hm (sqR K N).one hd1 (by
    rw [hz]; let A := sqR K N; show A.mul A.one A.zero = A.zero; lib_ring)
  exact one_ne_zero F h1 N (low_zero K N _ 0 hd1 (hi_IG N U _ hI))

end LibAccThm7

#print axioms LibAccThm7.baseA
#print axioms LibAccThm7.baseB
#print axioms LibAccThm7.step_k
#print axioms LibAccThm7.thm7
#print axioms LibAccThm7.one_ne_zero
#print axioms LibAccThm7.ps_ne_zero
