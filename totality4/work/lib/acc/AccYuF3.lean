/-
  lib/acc/AccYuF3.lean — T46 shared library, P vs NP cell 5' (round 607, Yu ladder Y6e). Yu's Theorem 7 (A), k = 0,
  over F_3 itself: if U is a list of m + 1 linear forms in N variables over F_3, independent, and every i-dimensional
  subspace of span(U) has support at least 4i - 2, then u_1^2 ... u_{m+1}^2 is not zero in F_3[x]/(x_i^2) (yu_f3).
  The forms are lifted through the tower F_9, F_81, ... (upT) to level N + m, which has enough distinct scalars
  (masks_cs); independence and the support bound go up level by level (indep_up, ms_up), Theorem 7 holds there
  (ps_ne_zeroB), and the product comes back down (ps_down). This removes the infinite-field assumption of the paper.
    upT, map_map', mono42, lift_all, yu_f3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLift
namespace LibAccYuF3
set_option autoImplicit false
open DetChain
open LibMod (ZN znR)
open LibAccSqZero (Sq sqR)
open LibAccThm5Lin (Fld)
open LibAccEch2 (Indep)
open LibAccQG (PS)
open LibAccMS (MS)
open LibAccTower (fld3 fld3_one two ns_two Ty lv masks_cs)
open LibAccThm7B (ps_ne_zeroB)
open LibAccLift (up indep_up ms_up ps_down len_map')

/-- Lifting F_3 forms to level j of the tower. -/
def upT (j : Nat) : (Nat → ZN 2) → Nat → Ty j :=
  Nat.rec (motive := fun j => (Nat → ZN 2) → Nat → Ty j) (fun u => up (znR 2) u) (fun j f u => up (lv j).K (f u)) j

theorem map_map' {X Y Z : Type} (f : X → Y) (g : Y → Z) : ∀ L : List X, L.map (fun x => g (f x)) = (L.map f).map g
  | [] => rfl
  | x :: L => congrArg (List.cons (g (f x))) (map_map' f g L)

theorem mono42 : ∀ i j, i ≤ j → (fun i => 4 * i - 2) i ≤ (fun i => 4 * i - 2) j :=
  fun _ _ h => Nat.sub_le_sub_right (Nat.mul_le_mul (Nat.le_refl 4) h) 2

/-- **Everything goes up the tower.** -/
theorem lift_all (N : Nat) (a : Nat → Nat) (ha : ∀ i j, i ≤ j → a i ≤ a j) (U : List (Nat → ZN 2))
    (hi : Indep (znR 2) N U) (hm : MS fld3 N a U) : ∀ j,
    Indep (lv j).K N (U.map (upT j)) ∧ MS (lv j).F N a (U.map (upT j)) ∧
      (PS (lv j).K N (U.map (upT j)) ≠ (sqR (lv j).K N).zero → PS (znR 2) N U ≠ (sqR (znR 2) N).zero)
  | 0 => ⟨indep_up two N U hi, ms_up fld3 fld3_one two ns_two N a ha U hm, fun h => ps_down two N U h⟩
  | j + 1 => by
    obtain ⟨i1, i2, i3⟩ := lift_all N a ha U hi hm j
    have e : U.map (upT (j + 1)) = (U.map (upT j)).map (up (lv j).K) := map_map' (upT j) (up (lv j).K) U
    rw [e]
    exact ⟨indep_up (lv j).β N _ i1, ms_up (lv j).F (lv j).h1 (lv j).β (lv j).ns N a ha _ i2,
      fun h => i3 (ps_down (lv j).β N _ h)⟩

/-- **Yu's Theorem 7 (A), k = 0, over F_3.** -/
theorem yu_f3 (N m : Nat) (U : List (Nat → ZN 2)) (hl : U.length = m + 1) (hi : Indep (znR 2) N U)
    (hm : MS fld3 N (fun i => 4 * i - 2) U) : PS (znR 2) N U ≠ (sqR (znR 2) N).zero := by
  obtain ⟨i1, i2, i3⟩ := lift_all N _ mono42 U hi hm (N + m)
  exact i3 (ps_ne_zeroB (lv (N + m)).F (lv (N + m)).h1 (lv (N + m)).cs (lv (N + m)).dist N m (masks_cs (N + m))
    _ (by rw [len_map']; exact hl) i1 i2)

end LibAccYuF3

#print axioms LibAccYuF3.upT
#print axioms LibAccYuF3.map_map'
#print axioms LibAccYuF3.mono42
#print axioms LibAccYuF3.lift_all
#print axioms LibAccYuF3.yu_f3
