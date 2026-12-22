/-
  lib/acc/AccParForm.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 187 (wall W35, KrwStep
  ceiling for parity): the exact De Morgan formula size of parity on 2^j variables. pf o j c is the balanced formula
  (x ⊕ y = (x ∧ ¬y) ∨ (¬x ∧ y)) for parity of x_o … x_{o+2^j−1} (c = true) or its negation (c = false), with exactly
  4^j leaves (lv_pf) and the right values (ev_pf). Together with khrap_par: parity of 2^j variables has formula size
  exactly 4^j (par_exact), so composing with parity blocks of size m multiplies formula size by at most m^2.
    pr, pvO, pf, lv_pf, ev_pf, pvO_shift, pv_pvO, pvO_add, pr_pvO, pf_par, par_exact
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKhCap

namespace LibAccParForm
open LibAccSubbot LibAccKhrap LibAccKhrapPar

/-- parity of x_o … x_{o+2^j−1}. -/
def pr (x : Nat → Bool) (o : Nat) : Nat → Bool
  | 0 => x o
  | j + 1 => bne (pr x o j) (pr x (o + 2 ^ j) j)

/-- parity of x_o … x_{o+k−1}. -/
def pvO (x : Nat → Bool) (o : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => bne (x o) (pvO x (o + 1) k)

def pf (o : Nat) : Nat → Bool → BF
  | 0, c => .lit o c
  | j + 1, true => .or (.and (pf o j true) (pf (o + 2 ^ j) j false)) (.and (pf o j false) (pf (o + 2 ^ j) j true))
  | j + 1, false => .or (.and (pf o j true) (pf (o + 2 ^ j) j true)) (.and (pf o j false) (pf (o + 2 ^ j) j false))

theorem lv_pf : ∀ (j o : Nat) (c : Bool), lv (pf o j c) = 4 ^ j
  | 0, _, _ => rfl
  | j + 1, o, true => by
    show lv (pf o j true) + lv (pf (o + 2 ^ j) j false) + (lv (pf o j false) + lv (pf (o + 2 ^ j) j true)) = 4 ^ j * 4
    rw [lv_pf j o true, lv_pf j (o + 2 ^ j) false, lv_pf j o false, lv_pf j (o + 2 ^ j) true]
    generalize 4 ^ j = t
    lib_nat
  | j + 1, o, false => by
    show lv (pf o j true) + lv (pf (o + 2 ^ j) j true) + (lv (pf o j false) + lv (pf (o + 2 ^ j) j false)) = 4 ^ j * 4
    rw [lv_pf j o true, lv_pf j (o + 2 ^ j) false, lv_pf j o false, lv_pf j (o + 2 ^ j) true]
    generalize 4 ^ j = t
    lib_nat

theorem ev_pf (x : Nat → Bool) : ∀ (j o : Nat), ev x (pf o j true) = pr x o j ∧ ev x (pf o j false) = !pr x o j
  | 0, o => ⟨rfl, rfl⟩
  | j + 1, o => by
    have h1 := ev_pf x j o
    have h2 := ev_pf x j (o + 2 ^ j)
    refine ⟨?_, ?_⟩
    · show ((ev x (pf o j true) && ev x (pf (o + 2 ^ j) j false)) || (ev x (pf o j false) && ev x (pf (o + 2 ^ j) j true))) =
        bne (pr x o j) (pr x (o + 2 ^ j) j)
      rw [h1.1, h1.2, h2.1, h2.2]
      cases pr x o j <;> cases pr x (o + 2 ^ j) j <;> rfl
    · show ((ev x (pf o j true) && ev x (pf (o + 2 ^ j) j true)) || (ev x (pf o j false) && ev x (pf (o + 2 ^ j) j false))) =
        !bne (pr x o j) (pr x (o + 2 ^ j) j)
      rw [h1.1, h1.2, h2.1, h2.2]
      cases pr x o j <;> cases pr x (o + 2 ^ j) j <;> rfl

theorem pvO_shift (a : Bool) (v : List Bool) : ∀ (k o : Nat), pvO (gt (a :: v)) (o + 1) k = pvO (gt v) o k
  | 0, _ => rfl
  | k + 1, o => by
    show bne (gt (a :: v) (o + 1)) (pvO (gt (a :: v)) (o + 1 + 1) k) = bne (gt v o) (pvO (gt v) (o + 1) k)
    rw [pvO_shift a v k (o + 1)]
    rfl

theorem pv_pvO : ∀ v : List Bool, pv v = pvO (gt v) 0 v.length
  | [] => rfl
  | a :: v => by
    show bne a (pv v) = bne (gt (a :: v) 0) (pvO (gt (a :: v)) (0 + 1) v.length)
    rw [pvO_shift a v v.length 0, pv_pvO v]
    rfl

theorem pvO_add (x : Nat → Bool) : ∀ (a o b : Nat), pvO x o (a + b) = bne (pvO x o a) (pvO x (o + a) b)
  | 0, o, b => by
    rw [Nat.zero_add]
    show pvO x o b = bne false (pvO x (o + 0) b)
    cases pvO x o b <;> rfl
  | a + 1, o, b => by
    have e : a + 1 + b = (a + b) + 1 := by lib_nat
    rw [e]
    show bne (x o) (pvO x (o + 1) (a + b)) = bne (bne (x o) (pvO x (o + 1) a)) (pvO x (o + (a + 1)) b)
    have e2 : o + (a + 1) = o + 1 + a := by lib_nat
    rw [pvO_add x a (o + 1) b, e2]
    cases x o <;> cases pvO x (o + 1) a <;> cases pvO x (o + 1 + a) b <;> rfl

theorem pr_pvO (x : Nat → Bool) : ∀ (j o : Nat), pr x o j = pvO x o (2 ^ j)
  | 0, o => by
    show x o = bne (x o) false
    cases x o <;> rfl
  | j + 1, o => by
    show bne (pr x o j) (pr x (o + 2 ^ j) j) = pvO x o (2 ^ j * 2)
    have e : 2 ^ j * 2 = 2 ^ j + 2 ^ j := by
      generalize 2 ^ j = t
      lib_nat
    rw [e, pvO_add, pr_pvO x j o, pr_pvO x j (o + 2 ^ j)]

/-- pf 0 j true computes parity of bit lists of length 2^j. -/
theorem pf_par (j : Nat) (v : List Bool) (hv : v.length = 2 ^ j) : ev (gt v) (pf 0 j true) = pv v := by
  rw [(ev_pf (gt v) j 0).1, pr_pvO, pv_pvO, hv]

/-- **Parity of 2^j variables has De Morgan formula size exactly 4^j.** -/
theorem par_exact (j : Nat) :
    lv (pf 0 j true) = 4 ^ j ∧ (∀ v : List Bool, v.length = 2 ^ j → ev (gt v) (pf 0 j true) = pv v) ∧
    (∀ F : BF, (∀ v : List Bool, v.length = 2 ^ j → ev (gt v) F = pv v) → 4 ^ j ≤ lv F) := by
  refine ⟨lv_pf j 0 true, pf_par j, fun F hF => ?_⟩
  have hp := LibAccSubbotDepth.pow_pos2 j
  match Nat.le.dest hp with
  | ⟨n, hn⟩ =>
    have hn' : 2 ^ j = n + 1 := by rw [← hn]; exact Nat.add_comm 1 n
    have h := khrap_par n F (fun v hv => hF v (hv.trans hn'.symm))
    rw [← hn'] at h
    refine Nat.le_trans (Nat.le_of_eq ?_) h
    exact (sq4 j)
where
  sq4 : ∀ j : Nat, 4 ^ j = 2 ^ j * 2 ^ j
    | 0 => rfl
    | j + 1 => by
      show 4 ^ j * 4 = 2 ^ j * 2 * (2 ^ j * 2)
      rw [sq4 j]
      generalize 2 ^ j = t
      lib_nat

end LibAccParForm

#print axioms LibAccParForm.lv_pf
#print axioms LibAccParForm.ev_pf
#print axioms LibAccParForm.pvO_shift
#print axioms LibAccParForm.pv_pvO
#print axioms LibAccParForm.pvO_add
#print axioms LibAccParForm.pr_pvO
#print axioms LibAccParForm.pf_par
#print axioms LibAccParForm.par_exact
