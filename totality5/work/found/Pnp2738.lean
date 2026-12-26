/-
  T330 piece 2738. found/Pnp2738 -- H67 path (i), piece K6f-20d1: one candidate's count, value wires.
  The candidate circuit of Pnp2714 rebuilt on the value-wire gadgets of Pnp2737 (ansW, candC). If the value wires
  carry the table values, the counter rows give the unary count of the hash lengths m < M whose threshold holds
  (cand_coreV, the value-wire form of Pnp2729.cand_coreL).
    * ansW, candC, cand_coreV.
  CIC dependence: none.
-/
import found.Pnp2737
namespace Found.Pnp2738
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2591 (wcnt)
open Found.Pnp2646 (cntB)
open Found.Pnp2696 (V RB)
open Found.Pnp2702 (rowsF cntA)
open Found.Pnp2713 (seqC outW)
open Found.Pnp2512 (mapL)
open Found.Pnp2591 (wcnt)
open Found.Pnp2699 (ptF)
open Found.Pnp2737 (seqC outW)
open Found.Pnp2714 (cntA_cntB cntA_lt)

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (W : List (Prod (List Nat) Nat))
  (ps : List (List Bool)) (y : List Bool) (g : Nat -> List (List Bool)) (hh : Nat) (G0 : Circ) (M : Nat)

/-- The answer formulas: the threshold wires below M, constant false above. -/
def ansW (i : Nat) : V :=
  cond (Nat.blt i M) (FmV.var (.inr (outW n L l f Cf W ps y g hh G0 i))) (FmV.cst false)

/-- The candidate's circuit: its gadgets and the counter rows. -/
def candC : Circ :=
  seqC n L l f Cf W ps y g hh G0 M ++
    rowsF (seqC n L l f Cf W ps y g hh G0 M).length (M + 1) (ansW n L l f Cf W ps y g hh G0 M) M

theorem cand_coreV (hC : forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y)) (x : Nat -> Bool)
    (hWK : forall p, List.Mem p W -> (forall w, List.Mem w p.1 -> w < G0.length) /\ p.2 < G0.length)
    (hv : forall p, List.Mem p W -> rdV x (evalC x G0) (.inr p.2) = f (mapL (evV (rdV x (evalC x G0))) (ptF p.1)))
    (hP : W.map (fun p => mapL (evV (rdV x (evalC x G0))) (ptF p.1)) = ps ++ [y])
    (ho : forall m, m < M -> (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) :
    (Exists fun rest => evalC x (candC n L l f Cf W ps y g hh G0 M) = evalC x G0 ++ rest) /\
    forall j, j < M + 1 ->
      rdW (evalC x (candC n L l f Cf W ps y g hh G0 M))
          ((seqC n L l f Cf W ps y g hh G0 M).length + M * (M + 1) + j) =
        Nat.ble j (cntB (fun m => Nat.ble hh (wcnt (Found.Pnp2644.hitZ m (l * L + 1)
          (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L (ps, y))) (g m))) M) := by
  obtain ⟨⟨r0, hr0⟩, hval⟩ := Found.Pnp2737.seq_valV n L l f Cf W ps y g hh G0 M hC x hWK hv hP ho hT M (Nat.le_refl M)
  generalize hS : seqC n L l f Cf W ps y g hh G0 M = S at hr0 hval
  have hK : (evalC x S).length = S.length := Found.Pnp2697.len_evalC x S
  have hans : forall i, RB S.length (ansW n L l f Cf W ps y g hh G0 M i) := by
    intro i
    unfold ansW
    cases e : Nat.blt i M with
    | false => exact True.intro
    | true =>
      show outW n L l f Cf W ps y g hh G0 i < S.length
      have := (hval i (Nat.le_of_ble_eq_true e)).1
      rw [hK] at this
      exact this
  have hC2 : candC n L l f Cf W ps y g hh G0 M = S ++ rowsF S.length (M + 1) (ansW n L l f Cf W ps y g hh G0 M) M := by
    unfold candC; rw [hS]
  rw [hC2, Found.Pnp679.evalC_app]
  have hinv := Found.Pnp2702.rows_val x (evalC x S) S.length (M + 1) (ansW n L l f Cf W ps y g hh G0 M) hK hans M
  obtain ⟨⟨r1, hr1⟩, _, _⟩ := hinv
  refine ⟨⟨r0 ++ r1, by rw [hr1, hr0, Found.Owf140.app_assoc']⟩, ?_⟩
  intro j hj
  rw [Found.Pnp2702.count_val x (evalC x S) S.length (M + 1) _ hK hans M j hj]
  apply congrArg (Nat.ble j)
  rw [<- cntA_cntB]
  apply cntA_lt
  intro i hi
  unfold ansW
  rw [show Nat.blt i M = true from Nat.ble_eq_true_of_le hi]
  exact (hval i hi).2
end

end Found.Pnp2738

#print axioms Found.Pnp2738.cand_coreV
