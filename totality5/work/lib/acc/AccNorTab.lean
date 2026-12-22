import lib.acc.AccTopTab
import lib.acc.AccMixedExp
/-
  lib/acc/AccNorTab.lean — T46 shared library, P vs NP cell 5' (round 339, wall W53: target AND). The F_3 table of
  NOR in the hv encoding (true ↦ 0, false ↦ 1, as in AccTopTab): norT m with ev norT y = hv([|y| = 0]) (ev_nor).
  With the all-ones table oneT (W oneT = deltaT ∅ (2^m), at most one nonzero coefficient, W_one) and the point mass
  δ_0 = oneT − norT (dz_eq) whose Walsh transform is oneT (W_dz, 2^m nonzero coefficients, nz_one), the NOR table
  has at least 2^m − 1 nonzero Walsh coefficients (nz_nor), so a character sum equal to norT has length ≥ 2^m − 1
  (nor_rank).
    oneT, norT, ev_one, ev_nor, add_zero_t, W_one, W_dz, nz_one, dz_eq, nz_nor, nor_rank
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccNorTab
open LibAccMod2Affine (sw)
open Found.Pnp2466 (Tab zero tadd tsc W deltaT pw nz nzb sh sumChi nz_sum nz_add nz_neg nz_delta W_add W_sc W_zero
  sc_zero sc_delta tadd_dbl tadd_self)
open Found.Pnp2466 (zadd zmul)
open Found.Pnp2466.Z3
open LibAccFormTab (FZ ev sw_sh)
open LibAccTopTab (hv)
open LibAccMixedExp (pw2)

def oneT : (m : Nat) → Tab m
  | 0 => a1
  | m + 1 => (oneT m, oneT m)

def norT : (m : Nat) → Tab m
  | 0 => a0
  | m + 1 => (norT m, oneT m)

theorem ev_one : ∀ (m : Nat) (y : Nat → Bool), ev m (oneT m) y = a1
  | 0, _ => rfl
  | m + 1, y => by
    show cond (y 0) (ev m (oneT m) (sh y)) (ev m (oneT m) (sh y)) = a1
    rw [ev_one m (sh y)]; cases y 0 <;> rfl

theorem ev_nor : ∀ (m : Nat) (y : Nat → Bool), ev m (norT m) y = hv (Nat.beq (sw (fun _ => 1) y m) 0)
  | 0, _ => rfl
  | m + 1, y => by
    show cond (y 0) (ev m (oneT m) (sh y)) (ev m (norT m) (sh y)) = hv (Nat.beq (sw (fun _ => 1) y (m + 1)) 0)
    rw [sw_sh, ev_one, ev_nor m (sh y)]
    show _ = hv (Nat.beq (cond (y 0) 1 0 + sw (fun _ => 1) (sh y) m) 0)
    cases y 0
    · show hv (Nat.beq (sw (fun _ => 1) (sh y) m) 0) = hv (Nat.beq (0 + sw (fun _ => 1) (sh y) m) 0)
      rw [Nat.zero_add]
    · show a1 = hv (Nat.beq (1 + sw (fun _ => 1) (sh y) m) 0)
      rw [Nat.add_comm]
      rfl

theorem add_zero_t : ∀ (m : Nat) (t : Tab m), tadd m t (zero m) = t
  | 0, a => by cases a <;> rfl
  | m + 1, (a, b) => by show (tadd m a (zero m), tadd m b (zero m)) = (a, b); rw [add_zero_t m a, add_zero_t m b]

theorem W_one : ∀ m, W m (oneT m) = deltaT m (fun _ => false) (pw m)
  | 0 => rfl
  | m + 1 => by
    show (tadd m (W m (oneT m)) (W m (oneT m)), tadd m (W m (oneT m)) (tsc a2 m (W m (oneT m))))
      = (deltaT m (fun _ => false) (zmul a2 (pw m)), zero m)
    rw [tadd_dbl, tadd_self, W_one m, sc_delta]

theorem W_dz : ∀ m, W m (deltaT m (fun _ => false) a1) = oneT m
  | 0 => rfl
  | m + 1 => by
    show (tadd m (W m (deltaT m (fun _ => false) a1)) (W m (zero m)),
      tadd m (W m (deltaT m (fun _ => false) a1)) (tsc a2 m (W m (zero m)))) = (oneT m, oneT m)
    rw [W_zero, sc_zero, add_zero_t, W_dz m]

theorem nz_one : ∀ m, nz m (oneT m) = pw2 m
  | 0 => rfl
  | m + 1 => by
    show nz m (oneT m) + nz m (oneT m) = 2 * pw2 m
    rw [nz_one m, Nat.two_mul]

theorem dz_eq : ∀ m, deltaT m (fun _ => false) a1 = tadd m (oneT m) (tsc a2 m (norT m))
  | 0 => rfl
  | m + 1 => by
    show (deltaT m (fun _ => false) a1, zero m) = (tadd m (oneT m) (tsc a2 m (norT m)), tadd m (oneT m) (tsc a2 m (oneT m)))
    rw [dz_eq m, tadd_self]

/-- **The NOR table has at least 2^m − 1 nonzero Walsh coefficients over F_3.** -/
theorem nz_nor (m : Nat) : pw2 m ≤ 1 + nz m (W m (norT m)) := by
  have e := nz_add m (W m (oneT m)) (tsc a2 m (W m (norT m)))
  rw [← W_sc, ← W_add, ← dz_eq, W_dz, nz_one, W_sc, nz_neg] at e
  have d : nz m (W m (oneT m)) ≤ 1 := by rw [W_one]; exact nz_delta m _ _
  exact Nat.le_trans e (Nat.add_le_add_right d _)

/-- **NOR_m is no sum of fewer than 2^m − 1 characters over F_3.** -/
theorem nor_rank (m : Nat) (L : List (Prod FZ (Nat → Bool))) (h : sumChi m L = norT m) : pw2 m ≤ 1 + L.length := by
  have e := nz_sum m L
  rw [h] at e
  exact Nat.le_trans (nz_nor m) (Nat.add_le_add_left e 1)

end LibAccNorTab

#print axioms LibAccNorTab.ev_one
#print axioms LibAccNorTab.ev_nor
#print axioms LibAccNorTab.add_zero_t
#print axioms LibAccNorTab.W_one
#print axioms LibAccNorTab.W_dz
#print axioms LibAccNorTab.nz_one
#print axioms LibAccNorTab.dz_eq
#print axioms LibAccNorTab.nz_nor
#print axioms LibAccNorTab.nor_rank
