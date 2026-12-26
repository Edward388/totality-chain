/-
  T330 piece 2709. found/Pnp2709 -- H67 path (i), piece K6f-13: selecting the least candidate on wires.
  sel K M k ub pb ys runs the selection step of Pnp2708 once per candidate y of ys (unary count formulas UY y, point
  bits YB y), starting from the best b given by formulas ub, pb, and returns the circuit and the formulas of the
  final best (wires of the last step, or ub, pb when ys is empty). If ub, pb, UY carry the counts A and bits of
  their candidates, all counts are at most M, and the count formulas read wires below K, then the final formulas
  carry the count and the bits of Pnp2636.aminA A b ys (sel_val).
    * cntW, bitW, cond_app, ble_big, sel, len_upto, len_stepC, sel_val.
  CIC dependence: none.
-/
import found.Pnp2708
import found.Pnp2636
namespace Found.Pnp2709
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC)
open Found.Pnp2696 (V RB)
open Found.Pnp2708 (stepC)
open Found.Pnp2636 (aminA)

/-- The count wires of a step after K (constant false past M). -/
def cntW (M K j : Nat) : V := cond (Nat.blt j (M + 1)) (FmV.var (.inr (K + 1 + j))) (FmV.cst false)

/-- The point wires of a step after K (constant false past k). -/
def bitW (M k K i : Nat) : V := cond (Nat.blt i k) (FmV.var (.inr (K + 1 + (M + 1) + i))) (FmV.cst false)

theorem cond_app {X : Type} (A : X -> Nat) (c : Bool) (b y : X) : cond c (A b) (A y) = A (cond c b y) := by
  cases c <;> rfl

theorem ble_big (j c M : Nat) (hc : c ≤ M) (hj : Nat.blt j (M + 1) = false) : Nat.ble j c = false := by
  cases e : Nat.ble j c with
  | false => rfl
  | true =>
    have h1 : j ≤ M := Nat.le_trans (Nat.le_of_ble_eq_true e) hc
    have h2 : Nat.blt j (M + 1) = true := Nat.ble_eq_true_of_le (Nat.succ_le_succ h1)
    rw [hj] at h2
    exact Bool.noConfusion h2

section
variable {X : Type} (M k : Nat) (UY : X -> Nat -> V) (YB : X -> Nat -> Bool)

/-- Run the selection step over the candidates; returns the circuit and the final best's formulas. -/
def sel : Nat -> (Nat -> V) -> (Nat -> V) -> List X -> Prod Circ (Prod (Nat -> V) (Nat -> V))
  | _, ub, pb, [] => ([], (ub, pb))
  | K, ub, pb, y :: ys =>
    (stepC K M k ub (UY y) pb (YB y) ++ (sel (K + 1 + (M + 1) + k) (cntW M K) (bitW M k K) ys).1,
      (sel (K + 1 + (M + 1) + k) (cntW M K) (bitW M k K) ys).2)

theorem len_upto : forall n, (Found.Pnp2702.upto n).length = n
  | 0 => rfl
  | n + 1 => by
    show (Found.Pnp2702.upto n ++ [n]).length = n + 1
    rw [Found.Pnp2621.len_app', len_upto n]
    rfl

theorem len_stepC (K : Nat) (ub uy pb : Nat -> V) (yb : Nat -> Bool) :
    (stepC K M k ub uy pb yb).length = 1 + (M + 1) + k := by
  unfold stepC
  rw [Found.Pnp2621.len_app', Found.Pnp2621.len_app', Found.Pnp2694.len_mapL, Found.Pnp2694.len_mapL,
    len_upto, len_upto]
  show 0 + 1 + (M + 1 + k) = 1 + (M + 1) + k
  lib_nat

/-- **The final formulas carry the least candidate.** -/
theorem sel_val (x : Nat -> Bool) (A : X -> Nat) (bits : X -> Nat -> Bool)
    (hYB : forall y i, YB y i = bits y i) :
    forall (ys : List X) (K : Nat) (vs : List Bool) (ub pb : Nat -> V) (b : X),
      vs.length = K -> A b ≤ M -> (forall y, List.Mem y ys -> A y ≤ M) ->
      (forall j, RB K (ub j)) -> (forall i, RB K (pb i)) -> (forall y j, RB K (UY y j)) ->
      (forall j, evV (rdV x vs) (ub j) = Nat.ble j (A b)) -> (forall i, i < k -> evV (rdV x vs) (pb i) = bits b i) ->
      (forall y, List.Mem y ys -> forall j, evV (rdV x vs) (UY y j) = Nat.ble j (A y)) ->
      (forall j, evV (rdV x (accC x vs (sel M k UY YB K ub pb ys).1)) ((sel M k UY YB K ub pb ys).2.1 j) =
          Nat.ble j (A (aminA A b ys))) /\
      (forall i, i < k -> evV (rdV x (accC x vs (sel M k UY YB K ub pb ys).1)) ((sel M k UY YB K ub pb ys).2.2 i) =
          bits (aminA A b ys) i)
  | [], _, _, _, _, _, _, _, _, _, _, _, hb, hp, _ => ⟨hb, hp⟩
  | y :: ys, K, vs, ub, pb, b, hK, hAb, hAy, hrb, hrp, hru, hb, hp, hu => by
    have hs := Found.Pnp2708.step_val x vs K M k hK ub (UY y) pb (YB y) (A b) (A y) hAb hrb (hru y) hrp hb (hu y (.head _))
    obtain ⟨⟨rest, hrest⟩, _, hcnt, hbit⟩ := hs
    generalize hV : accC x vs (stepC K M k ub (UY y) pb (YB y)) = vs' at hrest hcnt hbit
    have hlen' : vs'.length = K + 1 + (M + 1) + k := by
      rw [<- hV, Found.Pnp679.len_accC, hK, len_stepC]
      lib_nat
    have hKK : K ≤ K + 1 + (M + 1) + k :=
      Nat.le_trans (Nat.le_succ K) (Nat.le_trans (Nat.le_add_right (K + 1) (M + 1)) (Nat.le_add_right _ k))
    have hnext : A (cond (Nat.ble (A b) (A y)) b y) ≤ M := by
      cases Nat.ble (A b) (A y)
      · exact hAy y (.head _)
      · exact hAb
    have hrb' : forall j, RB (K + 1 + (M + 1) + k) (cntW M K j) := by
      intro j
      unfold cntW
      cases e : Nat.blt j (M + 1) with
      | false => exact True.intro
      | true =>
        show K + 1 + j < K + 1 + (M + 1) + k
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true e) _) (Nat.le_add_right _ _)
    have hrp' : forall i, RB (K + 1 + (M + 1) + k) (bitW M k K i) := by
      intro i
      unfold bitW
      cases e : Nat.blt i k with
      | false => exact True.intro
      | true =>
        show K + 1 + (M + 1) + i < K + 1 + (M + 1) + k
        exact Nat.add_lt_add_left (Nat.le_of_ble_eq_true e) _
    have hb' : forall j, evV (rdV x vs') (cntW M K j) = Nat.ble j (A (cond (Nat.ble (A b) (A y)) b y)) := by
      intro j
      unfold cntW
      cases e : Nat.blt j (M + 1) with
      | false => exact (ble_big j _ M hnext e).symm
      | true =>
        show rdW vs' (K + 1 + j) = _
        rw [hcnt j (Nat.le_of_ble_eq_true e), cond_app]
    have hp' : forall i, i < k -> evV (rdV x vs') (bitW M k K i) = bits (cond (Nat.ble (A b) (A y)) b y) i := by
      intro i hi
      unfold bitW
      have ei : Nat.blt i k = true := Nat.ble_eq_true_of_le hi
      rw [ei]
      show rdW vs' (K + 1 + (M + 1) + i) = _
      rw [hbit i hi, hp i hi, hYB]
      cases Nat.ble (A b) (A y) <;> rfl
    have ih := sel_val x A bits hYB ys (K + 1 + (M + 1) + k) vs' (cntW M K) (bitW M k K)
      (cond (Nat.ble (A b) (A y)) b y) hlen' hnext
      (fun y' hy' => hAy y' (.tail _ hy'))
      hrb' hrp' (fun y' j => Found.Pnp2696.rb_ext K _ hKK _ (hru y' j))
      hb' hp'
      (fun y' hy' j => by rw [hrest, Found.Pnp2696.ev_ext x vs rest _ (by rw [hK]; exact hru y' j)]; exact hu y' (.tail _ hy') j)
    have hacc : accC x vs (sel M k UY YB K ub pb (y :: ys)).1 =
        accC x vs' (sel M k UY YB (K + 1 + (M + 1) + k) (cntW M K) (bitW M k K) ys).1 := by
      show accC x vs (stepC K M k ub (UY y) pb (YB y) ++ _) = _
      rw [Found.Pnp679.accC_app, hV]
    rw [hacc]
    exact ih
end

end Found.Pnp2709

#print axioms Found.Pnp2709.cond_app
#print axioms Found.Pnp2709.ble_big
#print axioms Found.Pnp2709.len_upto
#print axioms Found.Pnp2709.len_stepC
#print axioms Found.Pnp2709.sel_val
