/-
  lib/acc/AccNWAdv.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: fixing the advice of the
  Nisan–Wigderson reconstruction in multiplied form (window 5, REQUESTS 2026-12-19 20:16 (2): no division). For any
  test T s u c (seed s of N = q·q bits, uniform tail u of m bits, guess c), if the total count
  Cr' = Σ_s Σ_u (T s u false + T s u true) exceeds X + 2·d, then some background z, tail u and guess c satisfy
    2^N · 2^m · 2 · #{y ∈ cube q : T (lay y z) u c} > 2^q · (X + 2·d),
  by the seed recount (AccNWRecount) and averaging by finite search (AccNWAvg).
    sum_mul_l, sum_pair         Σ c·S = c·Σ S, Σ over the two guesses
    total_eq                    Σ_z Σ_u Σ_c #{y : T (lay y z) u c} = 2^q · Cr'
    adv_fix                     the statement above
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWRecount

namespace LibAccNWAdv
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccPrgHybStr LibAccNWAvg LibAccNWRecount

theorem sum_mul_l {X : Type} (c : Nat) (S : X → Nat) : ∀ l : List X, sumS (fun s => c * S s) l = c * sumS S l
  | [] => (Nat.mul_zero c).symm
  | s :: l => by
    show c * S s + sumS (fun s => c * S s) l = c * (S s + sumS S l)
    rw [sum_mul_l c S l, Nat.left_distrib]

def gs : List Bool := [false, true]

theorem sum_pair (S : Bool → Nat) : sumS S gs = S false + S true := by
  show S false + (S true + 0) = _; rfl

variable (n m : Nat)

/-- **The total over backgrounds, tails and guesses.** -/
theorem total_eq (pi : List Nat) (T : List Bool → List Bool → Bool → Bool) :
    sumS (fun z => sumS (fun u => sumS (fun c => cntT (fun y => T (lay n pi y z) u c) (cube (n + 1))) gs) (cube m))
      (cube ((n + 1) * (n + 1))) =
    2 ^ (n + 1) * sumS (fun s => sumS (fun u => bv (T s u false) + bv (T s u true)) (cube m)) (cube ((n + 1) * (n + 1))) := by
  rw [swap_sum]
  have e1 : ∀ u : List Bool, sumS (fun z => sumS (fun c => cntT (fun y => T (lay n pi y z) u c) (cube (n + 1))) gs)
      (cube ((n + 1) * (n + 1))) =
      2 ^ (n + 1) * sumS (fun s => bv (T s u false) + bv (T s u true)) (cube ((n + 1) * (n + 1))) := by
    intro u
    rw [swap_sum, sum_pair, recount n pi (fun s => T s u false), recount n pi (fun s => T s u true), sumS_add',
      cnt_bridge, cnt_bridge]
    exact (Nat.left_distrib _ _ _).symm
  rw [LibAccFqRounds.sumS_congr e1, sum_mul_l, swap_sum]

/-- **Fixing the advice.** -/
theorem adv_fix (pi : List Nat) (T : List Bool → List Bool → Bool → Bool) (X d : Nat)
    (h : X + 2 * d < sumS (fun s => sumS (fun u => bv (T s u false) + bv (T s u true)) (cube m)) (cube ((n + 1) * (n + 1)))) :
    ∃ z u c, z ∈ cube ((n + 1) * (n + 1)) ∧ u ∈ cube m ∧ c ∈ gs ∧
      2 ^ (n + 1) * (X + 2 * d) < 2 ^ ((n + 1) * (n + 1)) * 2 ^ m * 2 * cntT (fun y => T (lay n pi y z) u c) (cube (n + 1)) := by
  let L := 2 ^ ((n + 1) * (n + 1)) * 2 ^ m * 2
  let B := 2 ^ (n + 1) * (X + 2 * d)
  have hq : 0 < 2 ^ (n + 1) := LibAccEwParam.one_le_pow 2 (by decide) _
  have hS : B < sumS (fun z => sumS (fun u => sumS (fun c => cntT (fun y => T (lay n pi y z) u c) (cube (n + 1))) gs) (cube m))
      (cube ((n + 1) * (n + 1))) := by
    rw [total_eq]; exact Nat.mul_lt_mul_of_pos_left h hq
  have hL : (cube ((n + 1) * (n + 1))).length * ((cube m).length * (gs.length * B)) =
      L * B := by
    rw [LibAccEwAvg.len_cube, LibAccEwAvg.len_cube]
    show 2 ^ ((n + 1) * (n + 1)) * (2 ^ m * (2 * B)) = 2 ^ ((n + 1) * (n + 1)) * 2 ^ m * 2 * B
    generalize 2 ^ ((n + 1) * (n + 1)) = P; generalize 2 ^ m = Q; lib_nat
  have hS' : (cube ((n + 1) * (n + 1))).length * ((cube m).length * (gs.length * B)) <
      sumS (fun z => sumS (fun u => sumS (fun c => L * cntT (fun y => T (lay n pi y z) u c) (cube (n + 1))) gs) (cube m))
        (cube ((n + 1) * (n + 1))) := by
    rw [hL]
    have e : ∀ z : List Bool, sumS (fun u => sumS (fun c => L * cntT (fun y => T (lay n pi y z) u c) (cube (n + 1))) gs) (cube m) =
        L * sumS (fun u => sumS (fun c => cntT (fun y => T (lay n pi y z) u c) (cube (n + 1))) gs) (cube m) := by
      intro z
      rw [← sum_mul_l]
      exact LibAccFqRounds.sumS_congr (fun u => sum_mul_l _ _ _) _
    rw [LibAccFqRounds.sumS_congr e, sum_mul_l]
    exact Nat.mul_lt_mul_of_pos_left hS (Nat.mul_le_mul (Nat.mul_le_mul (LibAccEwParam.one_le_pow 2 (by decide) _)
      (LibAccEwParam.one_le_pow 2 (by decide) _)) (by decide : 1 ≤ 2))
  match avg_ex _ _ _ hS' with
  | ⟨z, hz, h1⟩ =>
    match avg_ex _ _ _ h1 with
    | ⟨u, hu, h2⟩ =>
      match avg_ex _ _ _ h2 with
      | ⟨c, hc, h3⟩ => exact ⟨z, u, c, hz, hu, hc, h3⟩

end LibAccNWAdv

#print axioms LibAccNWAdv.sum_mul_l
#print axioms LibAccNWAdv.sum_pair
#print axioms LibAccNWAdv.total_eq
#print axioms LibAccNWAdv.adv_fix
