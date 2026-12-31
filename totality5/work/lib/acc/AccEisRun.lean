/-
  lib/acc/AccEisRun.lean — T46 shared library, P vs NP cell 5' (round 639, ladder Y10d). The rotation recursion of
  AccEisQ.run computes the character sum of the second count bit: with f = (-1)^(bit 1 of the count) split by the
  count mod 4 into eU (counts 0, 2) and eV (counts 1, 3), run l n is the pair of cube sums
  sum_x eU (cnt x) w^(lf l x) and sum_x eV (cnt x) w^(lf l x) (run_csum), so T l n = sum_x f(cnt x) w^(lf l x)
  equals u_n + v_n (T_run) and 4^n N4 (T l n) <= 8 * 15^n (T_bound).
    eU, eV, fI, cnt, lf, eU_succ, eV_succ, csum_congr, pmul_padd, pmul_csum, pmul_psc, zm_eq, pw_mul3, pw_md,
    psc_add, psc_neg, psub_eq, psc_csum, csum_padd, UU, VV, run_csum, T, T_run, T_bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEisSum
namespace LibAccEisRun
set_option autoImplicit false
open LibAccEisQ (mulw mulw2 zm padd psub step run n4 out_le)
open LibAccEisSum (pmul psc pw csum pw_add pw_per pmul_comm pmul_assoc pmul_one)
open LibMod (md)

def eU : Nat → Int
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => 0
  | c + 4 => eU c

def eV : Nat → Int
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -1
  | c + 4 => eV c

/-- (-1)^(bit 1 of c). -/
def fI (c : Nat) : Int := eU c + eV c

def cnt : List Bool → Nat
  | [] => 0
  | b :: w => cond b 1 0 + cnt w

/-- Linear form: coordinate at depth w.length has weight l (w.length). -/
def lf (l : Nat → Nat) : List Bool → Nat
  | [] => 0
  | b :: w => cond b (l w.length) 0 + lf l w

theorem eU_succ : ∀ c, eU (c + 1) = -eV c
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | c + 4 => eU_succ c

theorem eV_succ : ∀ c, eV (c + 1) = eU c
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | c + 4 => eV_succ c

theorem csum_congr : ∀ n (F G : List Bool → Int × Int), (∀ w, w.length = n → F w = G w) → csum n F = csum n G
  | 0, _, _, h => h [] rfl
  | n + 1, F, G, h => by
    show padd (csum n (fun w => F (false :: w))) (csum n (fun w => F (true :: w)))
      = padd (csum n (fun w => G (false :: w))) (csum n (fun w => G (true :: w)))
    rw [csum_congr n _ _ (fun w hw => h (false :: w) (congrArg (· + 1) hw)),
      csum_congr n _ _ (fun w hw => h (true :: w) (congrArg (· + 1) hw))]

theorem pmul_padd (z p q : Int × Int) : pmul z (padd p q) = padd (pmul z p) (pmul z q) := by
  obtain ⟨a, b⟩ := z; obtain ⟨c, d⟩ := p; obtain ⟨e, f⟩ := q
  unfold pmul padd; dsimp only
  rw [show a * (c + e) - b * (d + f) = a * c - b * d + (a * e - b * f) by lib_int,
    show a * (d + f) + b * (c + e) - b * (d + f) = a * d + b * c - b * d + (a * f + b * e - b * f) by lib_int]

theorem pmul_csum (z : Int × Int) : ∀ n (G : List Bool → Int × Int), pmul z (csum n G) = csum n (fun w => pmul z (G w))
  | 0, _ => rfl
  | n + 1, G => by
    show pmul z (padd (csum n (fun w => G (false :: w))) (csum n (fun w => G (true :: w))))
      = padd (csum n (fun w => pmul z (G (false :: w)))) (csum n (fun w => pmul z (G (true :: w))))
    rw [pmul_padd, pmul_csum z n, pmul_csum z n]

theorem pmul_psc (z : Int × Int) (a : Int) (p : Int × Int) : pmul z (psc a p) = psc a (pmul z p) := by
  obtain ⟨c, d⟩ := z; obtain ⟨e, f⟩ := p
  unfold pmul psc; dsimp only
  rw [show c * (a * e) - d * (a * f) = a * (c * e - d * f) by lib_int,
    show c * (a * f) + d * (a * e) - d * (a * f) = a * (c * f + d * e - d * f) by lib_int]

theorem zm_eq (p : Int × Int) : ∀ c, c < 3 → zm c p = pmul (pw c) p
  | 0, _ => (pmul_one p).symm
  | 1, _ => by
    obtain ⟨a, b⟩ := p
    show (-b, a - b) = ((0 : Int) * a - 1 * b, 0 * b + 1 * a - 1 * b)
    rw [show (0 : Int) * a - 1 * b = -b by lib_int, show (0 : Int) * b + 1 * a - 1 * b = a - b by lib_int]
  | 2, _ => by
    obtain ⟨a, b⟩ := p
    show (b - a, -a) = ((-1 : Int) * a - -1 * b, -1 * b + -1 * a - -1 * b)
    rw [show (-1 : Int) * a - -1 * b = b - a by lib_int, show (-1 : Int) * b + -1 * a - -1 * b = -a by lib_int]
  | k + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 k))

theorem pw_mul3 (j : Nat) : ∀ q, pw (3 * q + j) = pw j
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]
  | q + 1 => by
    rw [show 3 * (q + 1) + j = 3 * q + j + 3 by lib_nat, pw_per]
    exact pw_mul3 j q

theorem pw_md (k m : Nat) : pmul (pw (md 3 k)) (pw m) = pw (k + m) := by
  rw [← pw_add]
  have hs := LibMod.spec 3 k
  have e : k + m = 3 * LibMod.dv 3 k + (md 3 k + m) := by
    have h2 := congrArg (· + m) hs
    rw [Nat.add_assoc] at h2; exact h2
  rw [e, pw_mul3]

theorem psc_add (a b : Int) (p : Int × Int) : psc (a + b) p = padd (psc a p) (psc b p) := by
  obtain ⟨c, d⟩ := p
  unfold psc padd; dsimp only
  rw [show (a + b) * c = a * c + b * c by lib_int, show (a + b) * d = a * d + b * d by lib_int]

theorem psc_neg (a : Int) (p : Int × Int) : psc (-a) p = psc (-1) (psc a p) := by
  obtain ⟨c, d⟩ := p
  unfold psc; dsimp only
  rw [show -a * c = -1 * (a * c) by lib_int, show -a * d = -1 * (a * d) by lib_int]

theorem psub_eq (p q : Int × Int) : psub p q = padd p (psc (-1) q) := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  unfold psub padd psc; dsimp only
  rw [show a - c = a + -1 * c by lib_int, show b - d = b + -1 * d by lib_int]

theorem psc_csum (a : Int) : ∀ n (G : List Bool → Int × Int), psc a (csum n G) = csum n (fun w => psc a (G w))
  | 0, _ => rfl
  | n + 1, G => by
    show psc a (padd (csum n (fun w => G (false :: w))) (csum n (fun w => G (true :: w))))
      = padd (csum n (fun w => psc a (G (false :: w)))) (csum n (fun w => psc a (G (true :: w))))
    rw [← psc_csum a n, ← psc_csum a n]
    obtain ⟨p1, p2⟩ := csum n (fun w => G (false :: w))
    obtain ⟨q1, q2⟩ := csum n (fun w => G (true :: w))
    unfold psc padd; dsimp only
    rw [show a * (p1 + q1) = a * p1 + a * q1 by lib_int, show a * (p2 + q2) = a * p2 + a * q2 by lib_int]

theorem csum_padd : ∀ n (F G : List Bool → Int × Int), csum n (fun w => padd (F w) (G w)) = padd (csum n F) (csum n G)
  | 0, _, _ => rfl
  | n + 1, F, G => by
    show padd (csum n (fun w => padd (F (false :: w)) (G (false :: w)))) (csum n (fun w => padd (F (true :: w)) (G (true :: w))))
      = padd (padd (csum n (fun w => F (false :: w))) (csum n (fun w => F (true :: w))))
          (padd (csum n (fun w => G (false :: w))) (csum n (fun w => G (true :: w))))
    rw [csum_padd n, csum_padd n]
    obtain ⟨a1, a2⟩ := csum n (fun w => F (false :: w))
    obtain ⟨b1, b2⟩ := csum n (fun w => G (false :: w))
    obtain ⟨c1, c2⟩ := csum n (fun w => F (true :: w))
    obtain ⟨d1, d2⟩ := csum n (fun w => G (true :: w))
    unfold padd; dsimp only
    rw [show a1 + b1 + (c1 + d1) = a1 + c1 + (b1 + d1) by lib_int, show a2 + b2 + (c2 + d2) = a2 + c2 + (b2 + d2) by lib_int]

def UU (l : Nat → Nat) (n : Nat) : Int × Int := csum n (fun x => psc (eU (cnt x)) (pw (lf l x)))
def VV (l : Nat → Nat) (n : Nat) : Int × Int := csum n (fun x => psc (eV (cnt x)) (pw (lf l x)))

/-- **The rotation recursion is the character sum.** -/
theorem run_csum (l : Nat → Nat) : ∀ n, run l n = (UU l n, VV l n)
  | 0 => rfl
  | n + 1 => by
    have ih := run_csum l n
    show step (md 3 (l n)) (run l n) = (UU l (n + 1), VV l (n + 1))
    rw [ih]
    have hc : md 3 (l n) < 3 := LibMod.md_lt (Nat.succ_pos 2) (l n)
    show (psub (UU l n) (zm (md 3 (l n)) (VV l n)), padd (VV l n) (zm (md 3 (l n)) (UU l n)))
      = (padd (csum n (fun w => psc (eU (cnt (false :: w))) (pw (lf l (false :: w)))))
           (csum n (fun w => psc (eU (cnt (true :: w))) (pw (lf l (true :: w))))),
         padd (csum n (fun w => psc (eV (cnt (false :: w))) (pw (lf l (false :: w)))))
           (csum n (fun w => psc (eV (cnt (true :: w))) (pw (lf l (true :: w))))))
    have hFU : csum n (fun w => psc (eU (cnt (false :: w))) (pw (lf l (false :: w)))) = UU l n := by
      apply csum_congr; intro w _
      show psc (eU (0 + cnt w)) (pw (0 + lf l w)) = psc (eU (cnt w)) (pw (lf l w))
      rw [Nat.zero_add, Nat.zero_add]
    have hFV : csum n (fun w => psc (eV (cnt (false :: w))) (pw (lf l (false :: w)))) = VV l n := by
      apply csum_congr; intro w _
      show psc (eV (0 + cnt w)) (pw (0 + lf l w)) = psc (eV (cnt w)) (pw (lf l w))
      rw [Nat.zero_add, Nat.zero_add]
    rw [hFU, hFV]
    have hz : ∀ (G : List Bool → Int), zm (md 3 (l n)) (csum n (fun w => psc (G w) (pw (lf l w))))
        = csum n (fun w => psc (G w) (pw (lf l (true :: w)))) := by
      intro G
      rw [zm_eq _ _ hc, pmul_csum]
      apply csum_congr; intro w hw
      rw [pmul_psc, pw_md]
      show psc (G w) (pw (l n + lf l w)) = psc (G w) (pw (cond true (l w.length) 0 + lf l w))
      rw [hw]; rfl
    have hU : csum n (fun w => psc (eU (cnt (true :: w))) (pw (lf l (true :: w))))
        = psc (-1) (zm (md 3 (l n)) (VV l n)) := by
      unfold VV
      rw [hz, psc_csum]
      apply csum_congr; intro w _
      show psc (eU (1 + cnt w)) _ = _
      rw [Nat.add_comm, eU_succ, psc_neg]
    have hV : csum n (fun w => psc (eV (cnt (true :: w))) (pw (lf l (true :: w))))
        = zm (md 3 (l n)) (UU l n) := by
      unfold UU
      rw [hz]
      apply csum_congr; intro w _
      show psc (eV (1 + cnt w)) _ = _
      rw [Nat.add_comm, eV_succ]
    rw [hU, hV, psub_eq]

def T (l : Nat → Nat) (n : Nat) : Int × Int := csum n (fun x => psc (fI (cnt x)) (pw (lf l x)))

theorem T_run (l : Nat → Nat) (n : Nat) : T l n = padd (run l n).1 (run l n).2 := by
  rw [run_csum]
  show csum n (fun x => psc (eU (cnt x) + eV (cnt x)) (pw (lf l x))) = padd (UU l n) (VV l n)
  unfold UU VV
  rw [← csum_padd]
  apply csum_congr; intro w _
  exact psc_add _ _ _

/-- **4^n N4 (T l n) <= 8 * 15^n.** -/
theorem T_bound (l : Nat → Nat) (n : Nat) : 4 ^ n * n4 (T l n) ≤ 8 * 15 ^ n := by
  rw [T_run]; exact out_le l n

end LibAccEisRun

#print axioms LibAccEisRun.eU
#print axioms LibAccEisRun.eV
#print axioms LibAccEisRun.fI
#print axioms LibAccEisRun.cnt
#print axioms LibAccEisRun.lf
#print axioms LibAccEisRun.eU_succ
#print axioms LibAccEisRun.eV_succ
#print axioms LibAccEisRun.csum_congr
#print axioms LibAccEisRun.pmul_padd
#print axioms LibAccEisRun.pmul_csum
#print axioms LibAccEisRun.pmul_psc
#print axioms LibAccEisRun.zm_eq
#print axioms LibAccEisRun.pw_mul3
#print axioms LibAccEisRun.pw_md
#print axioms LibAccEisRun.psc_add
#print axioms LibAccEisRun.psc_neg
#print axioms LibAccEisRun.psub_eq
#print axioms LibAccEisRun.psc_csum
#print axioms LibAccEisRun.csum_padd
#print axioms LibAccEisRun.UU
#print axioms LibAccEisRun.VV
#print axioms LibAccEisRun.run_csum
#print axioms LibAccEisRun.T
#print axioms LibAccEisRun.T_run
#print axioms LibAccEisRun.T_bound
