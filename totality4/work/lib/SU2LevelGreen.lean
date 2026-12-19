/-
  lib/SU2LevelGreen.lean — T46 shared library: closed form of the handle matrix of SU(2) at level k (lib/SU2LevelHandle).
    Hd_step        i, n ≤ k, i + n even  ->
                   Hd (k+1) (i+1) (n+1) = Hd k i n + rw_ k i n + Σ_(a≤k+1) tr_ (k+1) a [a = i + n + 2]
    Hd_val         i ≤ n, i + n even  ->  Hd (n + d) i n = (i + 1)(d + 1)
    Hd_val'        the same for n ≤ i
    diag_sum       Σ_(i≤k) (i + 1)(k − i + 1) = C(k + 3, 3)
    three_sq       Zg k 3 = Σ_(i,n≤k) (Hd k i n)^2
    green_check    spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelEven

namespace LibSU2LevelGreen
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelRing LibSU2LevelSym
  LibSU2LevelGenus LibSU2LevelRow LibSU2LevelHandle LibSU2LevelLow

/-- **From level k to level k + 1.** -/
theorem Hd_step (k i n p : Nat) (hi : i ≤ k) (hn : n ≤ k) (h : i + n = p + p) :
    Hd (k + 1) (i + 1) (n + 1) = Hd k i n + rw_ k i n + sN (fun a => tr_ (k + 1) a * dl a (i + n + 2)) (k + 1 + 1) := by
  have pt : ∀ a, a < k + 1 + 1 → tr_ (k + 1) a * fus (k + 1) (i + 1) a (n + 1)
      = tr_ k a * fus k i a n + fus k i n a + tr_ (k + 1) a * dl a (i + n + 2) := by
    intro a ha
    rw [fus_swap (k + 1) (i + 1) a (n + 1), fus_ss k i n a (Nat.le_of_lt_succ ha), fus_swap k i a n, LibSU2PathSym.dl_symm (i + n + 2) a]
    match parity a with
    | Or.inl ⟨b, e⟩ =>
      rw [e, tr_step k b (by rw [← e]; exact Nat.le_of_lt_succ ha)]
      generalize tr_ k (b + b) = t; generalize fus k i n (b + b) = f; generalize dl (b + b) (i + n + 2) = u; lib_nat
    | Or.inr ⟨b, e⟩ =>
      rw [fus_of_zero k i n a (cg_odd i n a (p + b) (by rw [h, e]; lib_nat)), Nat.zero_add, Nat.mul_zero, Nat.zero_add]
  have c : sN (fun a => tr_ k a * fus k i a n + fus k i n a) (k + 1 + 1) = Hd k i n + rw_ k i n := by
    show sN (fun a => tr_ k a * fus k i a n + fus k i n a) (k + 1) + (tr_ k (k + 1) * fus k i (k + 1) n + fus k i n (k + 1)) = _
    rw [fus_wall_j, fus_wall_n, sN_add, Hd_mu k i n hi hn]; rfl
  rw [Hd_mu (k + 1) (i + 1) (n + 1) (Nat.succ_le_succ hi) (Nat.succ_le_succ hn), ← c, ← sN_add]
  exact sN_congr_lt _ _ _ pt

/-- **Closed form of the handle matrix.** -/
theorem Hd_val : ∀ i n d r, i ≤ n → i + n = r + r → Hd (n + d) i n = (i + 1) * (d + 1)
  | 0, n, d, r, _, h => by
    have e : n = r + r := (Nat.zero_add n).symm.trans h
    rw [Hd_vac (n + d) n (Nat.le_add_right n d), e, tr_even r d]; lib_nat
  | i + 1, 0, _, _, hin, _ => absurd hin (Nat.not_succ_le_zero i)
  | i + 1, n + 1, d, r, hin, h => by
    have hin' : i ≤ n := Nat.le_of_succ_le_succ hin
    match parity (i + n) with
    | Or.inr ⟨p, e⟩ =>
      exact absurd (h.symm.trans (by rw [show i + 1 + (n + 1) = i + n + 2 by lib_nat, e]; lib_nat)) (even_ne_odd r (p + 1))
    | Or.inl ⟨p, e⟩ =>
      have hik : i ≤ n + d := Nat.le_trans hin' (Nat.le_add_right n d)
      have ih := Hd_val i n d p hin' e
      rw [show n + 1 + d = n + d + 1 by lib_nat, Hd_step (n + d) i n p hik (Nat.le_add_right n d) e, ih]
      have sd := sum_delta (tr_ (n + d + 1)) (i + n + 2) (n + d + 1)
      match Nat.lt_or_ge i d with
      | Or.inl hlt =>
        match Nat.le.dest hlt with
        | ⟨x, hx⟩ =>
          have hx' : d = i + 1 + x := hx.symm
          have le2 : i + n + 2 ≤ n + d + 1 := by rw [hx']; exact Nat.le.intro (k := x) (by lib_nat)
          have t : tr_ (n + d + 1) (i + n + 2) = x + 1 := by
            rw [show n + d + 1 = p + 1 + (p + 1) + x by
                rw [hx', show n + (i + 1 + x) + 1 = i + n + (x + 2) by lib_nat, e]; lib_nat,
              show i + n + 2 = p + 1 + (p + 1) by rw [e]; lib_nat]
            exact tr_even (p + 1) x
          rw [sd.1 le2, t, row_low i n (n + d) hin' (by rw [Nat.add_comm i n]; exact Nat.add_le_add_left (Nat.le_of_lt hlt) n), hx']
          lib_nat
      | Or.inr hge =>
        have lt2 : n + d + 1 < i + n + 2 := by
          rw [show i + n + 2 = n + i + 1 + 1 by lib_nat]
          exact Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.add_le_add_left hge n))
        have rr : rw_ (n + d) i n = d + 1 := by
          rw [row_comm, row_refl (n + d) n d i rfl hik]
          exact row_low d i (n + d) hge (by rw [Nat.add_comm d i]; exact Nat.add_le_add_right hin' d)
        rw [sd.2 lt2, rr]; lib_nat

theorem Hd_val' (i n d r : Nat) (h : n ≤ i) (e : i + n = r + r) : Hd (i + d) i n = (n + 1) * (d + 1) := by
  rw [Hd_symm (i + d) i n (Nat.le_add_right i d) (Nat.le_trans h (Nat.le_add_right i d))]
  exact Hd_val n i d r h ((Nat.add_comm n i).trans e)

/-- **Σ_(i≤k) (i + 1)(k − i + 1) = C(k + 3, 3), from the trace of the handle matrix.** -/
theorem diag_sum (k : Nat) (w : Nat → Nat) (hw : ∀ i d, i + d = k → w i = (i + 1) * (d + 1)) :
    sN w (k + 1) = LibBinom.C (k + 3) 3 := by
  rw [← theta k, ← Hd_trace k]
  refine sN_congr_lt _ _ _ (fun i hi => ?_)
  match Nat.le.dest (Nat.le_of_lt_succ hi) with
  | ⟨d, e⟩ => rw [hw i d e, ← e]; exact (Hd_val i i d i (Nat.le_refl i) rfl).symm

/-- **Genus 3: the sum of the squares of the entries of the handle matrix.** -/
theorem three_sq (k : Nat) : Zg k 3 = sN (fun i => sN (fun n => Hd k i n * Hd k i n) (k + 1)) (k + 1) := by
  rw [← Zg_trace k 2]
  refine sN_congr_lt _ _ _ (fun i hi => ?_)
  show sN (fun m => Hd k i m * Hp k 1 m i) (k + 1) = _
  exact sN_congr_lt _ _ _ (fun m hm => by
    rw [Hp_one k m i (Nat.le_of_lt_succ hi), Hd_symm k m i (Nat.le_of_lt_succ hm) (Nat.le_of_lt_succ hi)])

/-- **Spot checks.** -/
theorem green_check : Hd 5 1 3 = 6 ∧ Hd 5 2 2 = 12 ∧ Hd 5 1 2 = 0 ∧ Hd 4 2 4 = 3 := by decide

end LibSU2LevelGreen

#print axioms LibSU2LevelGreen.Hd_step
#print axioms LibSU2LevelGreen.Hd_val
#print axioms LibSU2LevelGreen.Hd_val'
#print axioms LibSU2LevelGreen.diag_sum
#print axioms LibSU2LevelGreen.three_sq
#print axioms LibSU2LevelGreen.green_check
