/-
  lib/acc/AccThm5.lean — T46 shared library, P vs NP cell 5' (round 582, Yu ladder Y3c). Yu's Theorem 5
  (arXiv 2510.01300 v2) in the square-zero algebra A^n = K[x]/(x_i^2) over a field K of characteristic 3 with decidable
  zero, for a linear form u = sum_i c_i x_i with s = |supp u| nonzero coefficients:
    (1) if deg f <= k, s >= 2k+1 and f u = 0, then f = g u^2 for some g;
    (2) if deg f <= k, s >= 2k+2 and f u^2 = 0, then f = g u for some g      (thm5).
  Differences from the paper: degree <= k instead of degree exactly k, and g is any element (no degree); the
  induction then starts at k = 0 only (for k = 0, D f = 0 = 0 * e). Normalization c_x = 1 by scaling (norm1, norm2).
    setup, inv_nz, P1, P2, P1n, P2n, p1n_zero, p1n_succ, p2n, norm1, norm2, thm5
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccThm5Lin
import lib.acc.AccThm5Step
namespace LibAccThm5
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR cst var Ex Dx Ex_zero Dx_zero Ex_add Dx_add Ex_mul Dx_mul split var_sq beq_self')
open LibAccTopDeg (degLe degLe_zero degLe_add)
open LibAccALMTop (lin one_eq0 degLe_lin)
open LibAccThm5Lin (zeroAt lin_congr cst_zero Ex_lin Dx_lin Ex_var Dx_var three_sq lin_smul degLe_mul0 Dx_deg0 degLe_Dx degLe_Ex
  Fld scnt scnt_pos scnt_zeroAt scnt_smul)

variable {R : Type} {K : CRing R}

theorem setup (n : Nat) (c : Nat → R) (x : Nat) (hx : x < n) (hc : c x = K.one) :
    lin K c n = (sqR K n).add (lin K (zeroAt K c x) n) (var K n x) ∧
    Ex K n x (lin K (zeroAt K c x) n) = lin K (zeroAt K c x) n ∧
    Dx K n x (lin K (zeroAt K c x) n) = (sqR K n).zero := by
  refine ⟨?_, ?_, ?_⟩
  · have s := split K n x hx (lin K c n)
    rw [Ex_lin K n x c hx, Dx_lin K n x c hx, hc, ← one_eq0] at s
    rw [s]; let A := sqR K n; show A.add _ (A.mul (var K n x) A.one) = A.add _ (var K n x); lib_ring
  · rw [Ex_lin K n x _ hx]
    exact lin_congr K n _ _ (fun i _ => by
      show cond (Nat.beq i x) K.zero (cond (Nat.beq i x) K.zero (c i)) = cond (Nat.beq i x) K.zero (c i)
      cases Nat.beq i x <;> rfl)
  · rw [Dx_lin K n x _ hx]
    show cst K (cond (Nat.beq x x) K.zero (c x)) n = _
    rw [beq_self']; exact cst_zero K n

theorem inv_nz (F : Fld K) (b : R) (hb : F.dz b = false) : F.dz (F.inv b) = false := by
  cases h : F.dz (F.inv b)
  · rfl
  · have z := F.hz _ h
    have o := F.hinv b hb
    rw [z] at o
    have e : b = K.mul (K.mul K.zero b) b := by
      have q : K.mul K.zero b = K.zero := by lib_ring
      rw [o] at q
      have r : b = K.mul K.one b := by lib_ring
      rw [r, q]; lib_ring
    have e2 : K.mul (K.mul K.zero b) b = K.zero := by lib_ring
    exact absurd (e.trans e2) (F.hnz b hb)

variable (F : Fld K) (n : Nat)

def P1 (k : Nat) : Prop := ∀ (c : Nat → R) (f : Sq R n), degLe K n f k → 2 * k + 1 ≤ scnt F.dz c n →
  (sqR K n).mul f (lin K c n) = (sqR K n).zero → ∃ g, f = (sqR K n).mul g ((sqR K n).mul (lin K c n) (lin K c n))

def P2 (k : Nat) : Prop := ∀ (c : Nat → R) (f : Sq R n), degLe K n f k → 2 * k + 2 ≤ scnt F.dz c n →
  (sqR K n).mul f ((sqR K n).mul (lin K c n) (lin K c n)) = (sqR K n).zero → ∃ g, f = (sqR K n).mul g (lin K c n)

def P1n (k : Nat) : Prop := ∀ (c : Nat → R) (x : Nat) (f : Sq R n), x < n → c x = K.one → F.dz (c x) = false →
  degLe K n f k → 2 * k + 1 ≤ scnt F.dz c n →
  (sqR K n).mul f (lin K c n) = (sqR K n).zero → ∃ g, f = (sqR K n).mul g ((sqR K n).mul (lin K c n) (lin K c n))

def P2n (k : Nat) : Prop := ∀ (c : Nat → R) (x : Nat) (f : Sq R n), x < n → c x = K.one → F.dz (c x) = false →
  degLe K n f k → 2 * k + 2 ≤ scnt F.dz c n →
  (sqR K n).mul f ((sqR K n).mul (lin K c n) (lin K c n)) = (sqR K n).zero → ∃ g, f = (sqR K n).mul g (lin K c n)

theorem p1n_zero : P1n F n 0 := by
  intro c x f hx hc _ hf _ h
  obtain ⟨hu, hEe, hDe⟩ := setup n c x hx hc
  rw [hu] at h ⊢
  refine ⟨(sqR K n).neg (sqR K n).zero, ?_⟩
  have hg : Dx K n x f = (sqR K n).mul (sqR K n).zero (lin K (zeroAt K c x) n) := by
    rw [Dx_deg0 K n x f hf]; let A := sqR K n; show A.zero = A.mul A.zero _; lib_ring
  exact LibAccThm5Step.step1 (A := sqR K n) (E := Ex K n x) (D := Dx K n x) (E_add := Ex_add K n x) (D_add := Dx_add K n x)
    (D_mul := Dx_mul K n x) (D_zero := Dx_zero K n x) (X := var K n x) (e := lin K (zeroAt K c x) n) (Ee := hEe) (De := hDe)
    (EX := Ex_var K n x) (DX := Dx_var K n x hx) (XX := var_sq K n x) (spl := split K n x hx) (three := three_sq K F.three' n)
    f _ h hg

theorem p1n_succ (k : Nat) (hP : P2 F n k) : P1n F n (k + 1) := by
  intro c x f hx hc hcz hf hs h
  obtain ⟨hu, hEe, hDe⟩ := setup n c x hx hc
  have hsz : 2 * k + 2 ≤ scnt F.dz (zeroAt K c x) n := by
    rw [← scnt_zeroAt F c n x hx hcz] at hs; exact Nat.le_of_succ_le_succ hs
  rw [hu] at h ⊢
  let e := lin K (zeroAt K c x) n
  have q := LibAccThm5Step.du_eq (A := sqR K n) (E := Ex K n x) (D := Dx K n x) (E_add := Ex_add K n x) (D_add := Dx_add K n x)
    (D_mul := Dx_mul K n x) (D_zero := Dx_zero K n x) (X := var K n x) (e := e) (Ee := hEe) (De := hDe)
    (EX := Ex_var K n x) (DX := Dx_var K n x hx) f h
  have qE := congrArg (Ex K n x) h
  rw [Ex_mul, Ex_add, hEe, Ex_var, Ex_zero] at qE
  have h2 : (sqR K n).mul (Dx K n x f) ((sqR K n).mul e e) = (sqR K n).zero := by
    have r : (sqR K n).mul (Dx K n x f) ((sqR K n).mul e e)
        = (sqR K n).add ((sqR K n).mul ((sqR K n).add ((sqR K n).mul (Dx K n x f) e) (Ex K n x f)) e)
            ((sqR K n).neg ((sqR K n).mul (Ex K n x f) ((sqR K n).add e (sqR K n).zero))) := by
      let A := sqR K n
      show A.mul (Dx K n x f) (A.mul e e) = A.add (A.mul (A.add (A.mul (Dx K n x f) e) (Ex K n x f)) e) (A.neg (A.mul (Ex K n x f) (A.add e A.zero)))
      lib_ring
    rw [r, q, qE]; let A := sqR K n; show A.add (A.mul A.zero e) (A.neg A.zero) = A.zero; lib_ring
  obtain ⟨g, hg⟩ := hP (zeroAt K c x) (Dx K n x f) (degLe_Dx K n x f k hf) hsz h2
  exact ⟨_, LibAccThm5Step.step1 (A := sqR K n) (E := Ex K n x) (D := Dx K n x) (E_add := Ex_add K n x) (D_add := Dx_add K n x)
    (D_mul := Dx_mul K n x) (D_zero := Dx_zero K n x) (X := var K n x) (e := e) (Ee := hEe) (De := hDe)
    (EX := Ex_var K n x) (DX := Dx_var K n x hx) (XX := var_sq K n x) (spl := split K n x hx) (three := three_sq K F.three' n)
    f g h hg⟩

theorem p2n (k : Nat) (hP : P1 F n k) : P2n F n k := by
  intro c x f hx hc hcz hf hs h
  obtain ⟨hu, hEe, hDe⟩ := setup n c x hx hc
  have hsz : 2 * k + 1 ≤ scnt F.dz (zeroAt K c x) n := by
    rw [← scnt_zeroAt F c n x hx hcz] at hs; exact Nat.le_of_succ_le_succ hs
  rw [hu] at h ⊢
  let e := lin K (zeroAt K c x) n
  have q := LibAccThm5Step.step2a (A := sqR K n) (E := Ex K n x) (D := Dx K n x) (E_add := Ex_add K n x) (D_add := Dx_add K n x)
    (E_mul := Ex_mul K n x) (D_mul := Dx_mul K n x) (D_zero := Dx_zero K n x) (X := var K n x) (e := e) (Ee := hEe) (De := hDe)
    (EX := Ex_var K n x) (DX := Dx_var K n x hx) f h
  have hd : degLe K n ((sqR K n).add ((sqR K n).add (Ex K n x f) (Ex K n x f)) ((sqR K n).mul (Dx K n x f) e)) k := by
    refine degLe_add K n _ _ k (degLe_add K n _ _ k (degLe_Ex K n x f k hf) (degLe_Ex K n x f k hf)) ?_
    cases k with
    | zero =>
      rw [Dx_deg0 K n x f hf]
      have z : (sqR K n).mul (sqR K n).zero e = (sqR K n).zero := by let A := sqR K n; show A.mul A.zero e = A.zero; lib_ring
      rw [z]; exact degLe_zero K n 0
    | succ j => exact degLe_mul0 K n _ _ j 1 (degLe_Dx K n x f j hf) (degLe_lin K _ n)
  obtain ⟨g, hg⟩ := hP (zeroAt K c x) _ hd hsz q
  have s := LibAccThm5Step.step2b (A := sqR K n) (E := Ex K n x) (D := Dx K n x) (X := var K n x) (e := e)
    (XX := var_sq K n x) (spl := split K n x hx) (three := three_sq K F.three' n) f g hg
  refine ⟨(sqR K n).add (Dx K n x f) ((sqR K n).mul ((sqR K n).neg g) ((sqR K n).add e ((sqR K n).neg (var K n x)))), s.trans ?_⟩
  let A := sqR K n
  show A.mul (A.add e (var K n x)) (A.add (Dx K n x f) (A.mul (A.neg g) (A.add e (A.neg (var K n x)))))
    = A.mul (A.add (Dx K n x f) (A.mul (A.neg g) (A.add e (A.neg (var K n x))))) (A.add e (var K n x)); lib_ring

theorem norm1 (k : Nat) (hP : P1n F n k) : P1 F n k := by
  intro c f hf hs h
  obtain ⟨x, hx, hcx⟩ := scnt_pos F.dz c n (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hs)
  let a := F.inv (c x)
  have ha : F.dz a = false := inv_nz F (c x) hcx
  have hl := lin_smul K a c n
  have hc1 : K.mul a (c x) = K.one := F.hinv (c x) hcx
  have hcz : F.dz (K.mul a (c x)) = false := by rw [F.dz_mul a (c x) ha]; exact hcx
  have h' : (sqR K n).mul f (lin K (fun i => K.mul a (c i)) n) = (sqR K n).zero := by
    rw [hl]
    have r : (sqR K n).mul f ((sqR K n).mul (cst K a n) (lin K c n)) = (sqR K n).mul (cst K a n) ((sqR K n).mul f (lin K c n)) := by
      let A := sqR K n; show A.mul f (A.mul (cst K a n) (lin K c n)) = A.mul (cst K a n) (A.mul f (lin K c n)); lib_ring
    rw [r, h]; let A := sqR K n; show A.mul (cst K a n) A.zero = A.zero; lib_ring
  obtain ⟨g, hg⟩ := hP (fun i => K.mul a (c i)) x f hx hc1 hcz hf (by rw [scnt_smul F a ha c n]; exact hs) h'
  rw [hl] at hg
  refine ⟨(sqR K n).mul g ((sqR K n).mul (cst K a n) (cst K a n)), hg.trans ?_⟩
  let A := sqR K n
  show A.mul g (A.mul (A.mul (cst K a n) (lin K c n)) (A.mul (cst K a n) (lin K c n)))
    = A.mul (A.mul g (A.mul (cst K a n) (cst K a n))) (A.mul (lin K c n) (lin K c n))
  lib_ring

theorem norm2 (k : Nat) (hP : P2n F n k) : P2 F n k := by
  intro c f hf hs h
  obtain ⟨x, hx, hcx⟩ := scnt_pos F.dz c n (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hs)
  let a := F.inv (c x)
  have ha : F.dz a = false := inv_nz F (c x) hcx
  have hl := lin_smul K a c n
  have hc1 : K.mul a (c x) = K.one := F.hinv (c x) hcx
  have hcz : F.dz (K.mul a (c x)) = false := by rw [F.dz_mul a (c x) ha]; exact hcx
  have h' : (sqR K n).mul f ((sqR K n).mul (lin K (fun i => K.mul a (c i)) n) (lin K (fun i => K.mul a (c i)) n)) = (sqR K n).zero := by
    rw [hl]
    have r : (sqR K n).mul f ((sqR K n).mul ((sqR K n).mul (cst K a n) (lin K c n)) ((sqR K n).mul (cst K a n) (lin K c n)))
        = (sqR K n).mul ((sqR K n).mul (cst K a n) (cst K a n)) ((sqR K n).mul f ((sqR K n).mul (lin K c n) (lin K c n))) := by
      let A := sqR K n
      show A.mul f (A.mul (A.mul (cst K a n) (lin K c n)) (A.mul (cst K a n) (lin K c n)))
        = A.mul (A.mul (cst K a n) (cst K a n)) (A.mul f (A.mul (lin K c n) (lin K c n)))
      lib_ring
    rw [r, h]; let A := sqR K n; show A.mul (A.mul (cst K a n) (cst K a n)) A.zero = A.zero; lib_ring
  obtain ⟨g, hg⟩ := hP (fun i => K.mul a (c i)) x f hx hc1 hcz hf (by rw [scnt_smul F a ha c n]; exact hs) h'
  rw [hl] at hg
  refine ⟨(sqR K n).mul g (cst K a n), hg.trans ?_⟩
  let A := sqR K n
  show A.mul g (A.mul (cst K a n) (lin K c n)) = A.mul (A.mul g (cst K a n)) (lin K c n)
  lib_ring

/-- **Yu's Theorem 5.** -/
theorem thm5 : ∀ k, P1 F n k ∧ P2 F n k
  | 0 => ⟨norm1 F n 0 (p1n_zero F n), norm2 F n 0 (p2n F n 0 (norm1 F n 0 (p1n_zero F n)))⟩
  | k + 1 =>
    have h1 : P1 F n (k + 1) := norm1 F n (k + 1) (p1n_succ F n k (thm5 k).2)
    ⟨h1, norm2 F n (k + 1) (p2n F n (k + 1) h1)⟩

end LibAccThm5

#print axioms LibAccThm5.setup
#print axioms LibAccThm5.inv_nz
#print axioms LibAccThm5.P1
#print axioms LibAccThm5.P2
#print axioms LibAccThm5.P1n
#print axioms LibAccThm5.P2n
#print axioms LibAccThm5.p1n_zero
#print axioms LibAccThm5.p1n_succ
#print axioms LibAccThm5.p2n
#print axioms LibAccThm5.norm1
#print axioms LibAccThm5.norm2
#print axioms LibAccThm5.thm5
