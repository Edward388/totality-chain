/-
  lib/acc/AccEis6.lean — T46 shared library, P vs NP cell 5' (round 644, ladder Y11a). Character sums with sixth roots
  of unity: zeta = 1 + w = e^(i pi/3) as the pair (1, 1), pw6 k = zeta^k (pw6_add, pw6_md). The rotation step
  (u, v) -> (u - z v, v + z u) for the six units z = zeta^c keeps 4 Q' <= 15 Q (step6_le), so the character sum
  T6 l n = sum_x (-1)^(bit 1 of the count) zeta^(lf l x) satisfies 4^n N4 (T6 l n) <= 8 * 15^n (T6_bound), and
  N4 of a cube sum is the double sum with c6 k = 2 Re zeta^k (nI_csum6). Mod 6 version of AccEisQ/AccEisRun/AccEisSum.
    pw6, pw6_add, pw6_six, pw6_mul6, pw6_md, step6, fin0, step6_le, run6, run6_le, out6_le, UU6, VV6, run6_csum,
    T6, T6_run, T6_bound, c6, pw6_per, lam_pw6, pconj_pw6, bil_pw6, nI_csum6
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEisRun
namespace LibAccEis6
set_option autoImplicit false
open LibAccEisQ (padd psub nI n4 dI n4_cast cast_eq d_bound fin n4_sum Qn)
open LibAccEisSum (pmul pconj psc lam bil csum isum pmul_comm pmul_assoc pmul_one pconj_mul bil_lam nI_bil
  bil_csum2 bil_psc isum_congr)
open LibAccEisRun (eU eV fI cnt lf eU_succ eV_succ csum_congr pmul_csum pmul_psc psc_add psc_neg psub_eq psc_csum
  csum_padd)
open LibMod (md)

def pw6 : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 => pmul (1, 1) (pw6 k)

theorem pw6_add (i : Nat) : ∀ j, pw6 (i + j) = pmul (pw6 i) (pw6 j)
  | 0 => by
    show pw6 i = pmul (pw6 i) (1, 0)
    rw [pmul_comm, pmul_one]
  | j + 1 => by
    show pmul (1, 1) (pw6 (i + j)) = pmul (pw6 i) (pmul (1, 1) (pw6 j))
    rw [pw6_add i j, ← pmul_assoc, pmul_comm (1, 1) (pw6 i), pmul_assoc]

theorem pw6_six : pw6 6 = (1, 0) := rfl

theorem pw6_mul6 (j : Nat) : ∀ q, pw6 (6 * q + j) = pw6 j
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]
  | q + 1 => by
    rw [show 6 * (q + 1) + j = (6 * q + j) + 6 by lib_nat, pw6_add, pw6_six, pmul_comm, pmul_one]
    exact pw6_mul6 j q

theorem pw6_md (k m : Nat) : pmul (pw6 (md 6 k)) (pw6 m) = pw6 (k + m) := by
  rw [← pw6_add]
  have hs := LibMod.spec 6 k
  have e : k + m = 6 * LibMod.dv 6 k + (md 6 k + m) := by
    have h2 := congrArg (· + m) hs
    rw [Nat.add_assoc] at h2; exact h2
  rw [e, pw6_mul6]

def step6 (c : Nat) (p : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  (psub p.1 (pmul (pw6 c) p.2), padd p.2 (pmul (pw6 c) p.1))

theorem fin0 (A Q : Nat) (h : (A : Int) = 2 * (Q : Int)) : 4 * A ≤ 15 * Q := by
  have h2 : A = 2 * Q := cast_eq (by rw [Int.natCast_mul]; exact h)
  rw [h2]
  have e : 15 * Q = 4 * (2 * Q) + 7 * Q := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

/-- **One step with a sixth root of unity: 4 Q' <= 15 Q.** -/
theorem step6_le (c : Nat) (hc : c < 6) (u v : Int × Int) :
    4 * (n4 (step6 c (u, v)).1 + n4 (step6 c (u, v)).2) ≤ 15 * (n4 u + n4 v) := by
  have hd := d_bound u v
  show 4 * (n4 (psub u (pmul (pw6 c) v)) + n4 (padd v (pmul (pw6 c) u))) ≤ 15 * (n4 u + n4 v)
  have hc' : ((n4 (psub u (pmul (pw6 c) v)) + n4 (padd v (pmul (pw6 c) u)) : Nat) : Int)
      = nI (psub u (pmul (pw6 c) v)) + nI (padd v (pmul (pw6 c) u)) := by
    rw [Int.natCast_add, n4_cast, n4_cast]
  have hq : ((n4 u + n4 v : Nat) : Int) = nI u + nI v := by rw [Int.natCast_add, n4_cast, n4_cast]
  obtain ⟨a, b⟩ := u; obtain ⟨e, f⟩ := v
  match c, hc with
  | 0, _ =>
    apply fin0; rw [hc', hq]
    show nI (psub (a, b) (pmul (1, 0) (e, f))) + nI (padd (e, f) (pmul (1, 0) (a, b))) = 2 * (nI (a, b) + nI (e, f))
    unfold nI psub padd pmul; dsimp only; lib_int
  | 1, _ =>
    apply fin _ _ (dI (a, b) (e, f)) hd; apply Or.inl; rw [hc', hq]
    show nI (psub (a, b) (pmul (1, 1) (e, f))) + nI (padd (e, f) (pmul (1, 1) (a, b)))
      = 2 * (nI (a, b) + nI (e, f)) - 12 * dI (a, b) (e, f)
    unfold nI psub padd pmul dI; dsimp only; lib_int
  | 2, _ =>
    apply fin _ _ (dI (a, b) (e, f)) hd; apply Or.inl; rw [hc', hq]
    show nI (psub (a, b) (pmul (0, 1) (e, f))) + nI (padd (e, f) (pmul (0, 1) (a, b)))
      = 2 * (nI (a, b) + nI (e, f)) - 12 * dI (a, b) (e, f)
    unfold nI psub padd pmul dI; dsimp only; lib_int
  | 3, _ =>
    apply fin0; rw [hc', hq]
    show nI (psub (a, b) (pmul (-1, 0) (e, f))) + nI (padd (e, f) (pmul (-1, 0) (a, b))) = 2 * (nI (a, b) + nI (e, f))
    unfold nI psub padd pmul; dsimp only; lib_int
  | 4, _ =>
    apply fin _ _ (dI (a, b) (e, f)) hd; apply Or.inr; rw [hc', hq]
    show nI (psub (a, b) (pmul (-1, -1) (e, f))) + nI (padd (e, f) (pmul (-1, -1) (a, b)))
      = 2 * (nI (a, b) + nI (e, f)) + 12 * dI (a, b) (e, f)
    unfold nI psub padd pmul dI; dsimp only; lib_int
  | 5, _ =>
    apply fin _ _ (dI (a, b) (e, f)) hd; apply Or.inr; rw [hc', hq]
    show nI (psub (a, b) (pmul (0, -1) (e, f))) + nI (padd (e, f) (pmul (0, -1) (a, b)))
      = 2 * (nI (a, b) + nI (e, f)) + 12 * dI (a, b) (e, f)
    unfold nI psub padd pmul dI; dsimp only; lib_int
  | k + 6, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))

def run6 (l : Nat → Nat) : Nat → (Int × Int) × (Int × Int)
  | 0 => ((1, 0), (0, 0))
  | n + 1 => step6 (md 6 (l n)) (run6 l n)

theorem run6_le (l : Nat → Nat) : ∀ n, 4 ^ n * Qn (run6 l n) ≤ 4 * 15 ^ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have ih := run6_le l n
    have hs : 4 * Qn (run6 l (n + 1)) ≤ 15 * Qn (run6 l n) := by
      show 4 * (n4 (step6 (md 6 (l n)) (run6 l n)).1 + n4 (step6 (md 6 (l n)) (run6 l n)).2)
        ≤ 15 * (n4 (run6 l n).1 + n4 (run6 l n).2)
      generalize run6 l n = p
      obtain ⟨u, v⟩ := p
      exact step6_le _ (LibMod.md_lt (Nat.succ_pos 5) (l n)) u v
    have e1 : 4 ^ (n + 1) * Qn (run6 l (n + 1)) = 4 ^ n * (4 * Qn (run6 l (n + 1))) := by
      generalize Qn (run6 l (n + 1)) = X; show 4 ^ n * 4 * X = 4 ^ n * (4 * X); lib_nat
    have e2 : 4 * 15 ^ (n + 1) = 15 * (4 * 15 ^ n) := by
      show 4 * (15 ^ n * 15) = 15 * (4 * 15 ^ n); lib_nat
    rw [e1, e2]
    refine Nat.le_trans (Nat.mul_le_mul_left _ hs) ?_
    have e3 : 4 ^ n * (15 * Qn (run6 l n)) = 15 * (4 ^ n * Qn (run6 l n)) := by
      generalize Qn (run6 l n) = X; generalize 4 ^ n = Y; lib_nat
    rw [e3]; exact Nat.mul_le_mul_left 15 ih

theorem out6_le (l : Nat → Nat) (n : Nat) : 4 ^ n * n4 (padd (run6 l n).1 (run6 l n).2) ≤ 8 * 15 ^ n := by
  have h1 := Nat.mul_le_mul_left (4 ^ n) (n4_sum (run6 l n).1 (run6 l n).2)
  have h2 := Nat.mul_le_mul_left 2 (run6_le l n)
  have e : 4 ^ n * (2 * (n4 (run6 l n).1 + n4 (run6 l n).2)) = 2 * (4 ^ n * Qn (run6 l n)) := by
    show 4 ^ n * (2 * Qn (run6 l n)) = 2 * (4 ^ n * Qn (run6 l n))
    generalize Qn (run6 l n) = X; generalize 4 ^ n = Y; lib_nat
  have e2 : 2 * (4 * 15 ^ n) = 8 * 15 ^ n := by generalize 15 ^ n = Y; lib_nat
  rw [e] at h1; rw [e2] at h2
  exact Nat.le_trans h1 h2

def UU6 (l : Nat → Nat) (n : Nat) : Int × Int := csum n (fun x => psc (eU (cnt x)) (pw6 (lf l x)))
def VV6 (l : Nat → Nat) (n : Nat) : Int × Int := csum n (fun x => psc (eV (cnt x)) (pw6 (lf l x)))

theorem run6_csum (l : Nat → Nat) : ∀ n, run6 l n = (UU6 l n, VV6 l n)
  | 0 => rfl
  | n + 1 => by
    have ih := run6_csum l n
    show step6 (md 6 (l n)) (run6 l n) = (UU6 l (n + 1), VV6 l (n + 1))
    rw [ih]
    show (psub (UU6 l n) (pmul (pw6 (md 6 (l n))) (VV6 l n)), padd (VV6 l n) (pmul (pw6 (md 6 (l n))) (UU6 l n)))
      = (padd (csum n (fun w => psc (eU (cnt (false :: w))) (pw6 (lf l (false :: w)))))
           (csum n (fun w => psc (eU (cnt (true :: w))) (pw6 (lf l (true :: w))))),
         padd (csum n (fun w => psc (eV (cnt (false :: w))) (pw6 (lf l (false :: w)))))
           (csum n (fun w => psc (eV (cnt (true :: w))) (pw6 (lf l (true :: w))))))
    have hFU : csum n (fun w => psc (eU (cnt (false :: w))) (pw6 (lf l (false :: w)))) = UU6 l n := by
      apply csum_congr; intro w _
      show psc (eU (0 + cnt w)) (pw6 (0 + lf l w)) = psc (eU (cnt w)) (pw6 (lf l w))
      rw [Nat.zero_add, Nat.zero_add]
    have hFV : csum n (fun w => psc (eV (cnt (false :: w))) (pw6 (lf l (false :: w)))) = VV6 l n := by
      apply csum_congr; intro w _
      show psc (eV (0 + cnt w)) (pw6 (0 + lf l w)) = psc (eV (cnt w)) (pw6 (lf l w))
      rw [Nat.zero_add, Nat.zero_add]
    rw [hFU, hFV]
    have hz : ∀ (G : List Bool → Int), pmul (pw6 (md 6 (l n))) (csum n (fun w => psc (G w) (pw6 (lf l w))))
        = csum n (fun w => psc (G w) (pw6 (lf l (true :: w)))) := by
      intro G
      rw [pmul_csum]
      apply csum_congr; intro w hw
      rw [pmul_psc, pw6_md]
      show psc (G w) (pw6 (l n + lf l w)) = psc (G w) (pw6 (cond true (l w.length) 0 + lf l w))
      rw [hw]; rfl
    have hU : csum n (fun w => psc (eU (cnt (true :: w))) (pw6 (lf l (true :: w))))
        = psc (-1) (pmul (pw6 (md 6 (l n))) (VV6 l n)) := by
      unfold VV6
      rw [hz, psc_csum]
      apply csum_congr; intro w _
      show psc (eU (1 + cnt w)) _ = _
      rw [Nat.add_comm, eU_succ, psc_neg]
    have hV : csum n (fun w => psc (eV (cnt (true :: w))) (pw6 (lf l (true :: w))))
        = pmul (pw6 (md 6 (l n))) (UU6 l n) := by
      unfold UU6
      rw [hz]
      apply csum_congr; intro w _
      show psc (eV (1 + cnt w)) _ = _
      rw [Nat.add_comm, eV_succ]
    rw [hU, hV, psub_eq]

def T6 (l : Nat → Nat) (n : Nat) : Int × Int := csum n (fun x => psc (fI (cnt x)) (pw6 (lf l x)))

theorem T6_run (l : Nat → Nat) (n : Nat) : T6 l n = padd (run6 l n).1 (run6 l n).2 := by
  rw [run6_csum]
  show csum n (fun x => psc (eU (cnt x) + eV (cnt x)) (pw6 (lf l x))) = padd (UU6 l n) (VV6 l n)
  unfold UU6 VV6
  rw [← csum_padd]
  apply csum_congr; intro w _
  exact psc_add _ _ _

/-- **4^n N4 (T6 l n) <= 8 * 15^n.** -/
theorem T6_bound (l : Nat → Nat) (n : Nat) : 4 ^ n * n4 (T6 l n) ≤ 8 * 15 ^ n := by
  rw [T6_run]; exact out6_le l n

/-- 2 Re zeta^k. -/
def c6 : Nat → Int
  | 0 => 2
  | 1 => 1
  | 2 => -1
  | 3 => -2
  | 4 => -1
  | 5 => 1
  | k + 6 => c6 k

theorem pw6_per (k : Nat) : pw6 (k + 6) = pw6 k := by
  rw [pw6_add k 6, pw6_six, pmul_comm, pmul_one]

theorem lam_pw6 : ∀ k, lam (pw6 k) = c6 k
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | k + 6 => by rw [pw6_per]; exact lam_pw6 k

theorem pconj_pw6 : ∀ j, pconj (pw6 j) = pw6 (5 * j)
  | 0 => rfl
  | j + 1 => by
    show pconj (pmul (1, 1) (pw6 j)) = pw6 (5 * j + 5)
    rw [pconj_mul, pconj_pw6 j, pw6_add (5 * j) 5, pmul_comm]
    rfl

theorem bil_pw6 (i j : Nat) : bil (pw6 i) (pw6 j) = c6 (i + 5 * j) := by
  rw [bil_lam, pconj_pw6, ← pw6_add, lam_pw6]

theorem nI_csum6 (n : Nat) (a : List Bool → Int) (l : List Bool → Nat) :
    nI (csum n (fun x => psc (a x) (pw6 (l x))))
      = 2 * isum n (fun x => isum n (fun y => a x * a y * c6 (l x + 5 * l y))) := by
  rw [nI_bil, bil_csum2]
  apply congrArg (2 * ·)
  apply isum_congr; intro x
  apply isum_congr; intro y
  rw [bil_psc, bil_pw6]

end LibAccEis6

#print axioms LibAccEis6.pw6
#print axioms LibAccEis6.pw6_add
#print axioms LibAccEis6.pw6_six
#print axioms LibAccEis6.pw6_mul6
#print axioms LibAccEis6.pw6_md
#print axioms LibAccEis6.step6
#print axioms LibAccEis6.fin0
#print axioms LibAccEis6.step6_le
#print axioms LibAccEis6.run6
#print axioms LibAccEis6.run6_le
#print axioms LibAccEis6.out6_le
#print axioms LibAccEis6.UU6
#print axioms LibAccEis6.VV6
#print axioms LibAccEis6.run6_csum
#print axioms LibAccEis6.T6
#print axioms LibAccEis6.T6_run
#print axioms LibAccEis6.T6_bound
#print axioms LibAccEis6.c6
#print axioms LibAccEis6.pw6_per
#print axioms LibAccEis6.lam_pw6
#print axioms LibAccEis6.pconj_pw6
#print axioms LibAccEis6.bil_pw6
#print axioms LibAccEis6.nI_csum6
