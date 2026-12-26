/-
  T330 piece 2714. found/Pnp2714 -- H67 path (i), piece K6f-15d: the count of one candidate on unary wires.
  After the M threshold gadgets of one candidate (Pnp2713.seqC), the counter rows of Pnp2702 over the wires outW 0 ..
  outW (M - 1) (ansW; constant false past M) put the number of thresholds met on unary wires: with
  K = (seqC M).length, wire K + M (M + 1) + j says Nat.ble j (cntB val M) for j <= M, where val m is the
  threshold value of gadget m, and the start values stay a prefix (cand_core).
    * ansW, cntA_lt, cntA_cntB, candC, cand_core.
  CIC dependence: none.
-/
import found.Pnp2713
namespace Found.Pnp2714
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2591 (wcnt)
open Found.Pnp2646 (cntB)
open Found.Pnp2696 (V RB)
open Found.Pnp2702 (rowsF cntA)
open Found.Pnp2713 (seqC outW)

theorem cntA_lt (a b : Nat -> Bool) : forall M, (forall i, i < M -> a i = b i) -> cntA a M = cntA b M
  | 0, _ => rfl
  | M + 1, h => by
    show cntA a M + cond (a M) 1 0 = cntA b M + cond (b M) 1 0
    rw [cntA_lt a b M (fun i hi => h i (Nat.lt_succ_of_lt hi)), h M (Nat.lt_succ_self M)]

theorem cntA_cntB (a : Nat -> Bool) : forall M, cntA a M = cntB a M
  | 0 => rfl
  | M + 1 => by
    show cntA a M + cond (a M) 1 0 = cntB a M + cond (a M) 1 0
    rw [cntA_cntB a M]

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat) (W : List (List Nat))
  (ps : List (List Bool)) (y : List Bool) (g : Nat -> List (List Bool)) (hh : Nat) (G0 : Circ) (M : Nat)

/-- The answer formulas: the threshold wires below M, constant false above. -/
def ansW (i : Nat) : V :=
  cond (Nat.blt i M) (FmV.var (.inr (outW n L l f Cf k base W ps y g hh G0 i))) (FmV.cst false)

/-- The candidate's circuit: its gadgets and the counter rows. -/
def candC : Circ :=
  seqC n L l f Cf k base W ps y g hh G0 M ++
    rowsF (seqC n L l f Cf k base W ps y g hh G0 M).length (M + 1) (ansW n L l f Cf k base W ps y g hh G0 M) M

theorem cand_core (hC : Found.Pnp2679.CSpec n L l f Cf) (x : Nat -> Bool)
    (hWk : forall ws, List.Mem ws W -> ws.length = k)
    (hWK : forall ws, List.Mem ws W -> forall w, List.Mem w ws -> w < G0.length)
    (hx : forall z : List Bool, z.length = k -> x (base + Found.Pnp2694.idx z) = f z)
    (hP : W.map (Found.Pnp2712.readW x (evalC x G0)) = ps ++ [y])
    (ho : forall m, (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) :
    (Exists fun rest => evalC x (candC n L l f Cf k base W ps y g hh G0 M) = evalC x G0 ++ rest) /\
    forall j, j < M + 1 ->
      rdW (evalC x (candC n L l f Cf k base W ps y g hh G0 M))
          ((seqC n L l f Cf k base W ps y g hh G0 M).length + M * (M + 1) + j) =
        Nat.ble j (cntB (fun m => Nat.ble hh (wcnt (Found.Pnp2644.hitZ m (l * L + 1)
          (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L (ps, y))) (g m))) M) := by
  obtain ⟨⟨r0, hr0⟩, hval⟩ := Found.Pnp2713.seq_val n L l f Cf k base W ps y g hh G0 hC x hWk hWK hx hP ho hT M
  generalize hS : seqC n L l f Cf k base W ps y g hh G0 M = S at hr0 hval
  have hK : (evalC x S).length = S.length := Found.Pnp2697.len_evalC x S
  have hans : forall i, RB S.length (ansW n L l f Cf k base W ps y g hh G0 M i) := by
    intro i
    unfold ansW
    cases e : Nat.blt i M with
    | false => exact True.intro
    | true =>
      show outW n L l f Cf k base W ps y g hh G0 i < S.length
      have := (hval i (Nat.le_of_ble_eq_true e)).1
      rw [hK] at this
      exact this
  have hC2 : candC n L l f Cf k base W ps y g hh G0 M = S ++ rowsF S.length (M + 1) (ansW n L l f Cf k base W ps y g hh G0 M) M := by
    unfold candC; rw [hS]
  rw [hC2, Found.Pnp679.evalC_app]
  have hinv := Found.Pnp2702.rows_val x (evalC x S) S.length (M + 1) (ansW n L l f Cf k base W ps y g hh G0 M) hK hans M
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

end Found.Pnp2714

#print axioms Found.Pnp2714.cntA_lt
#print axioms Found.Pnp2714.cntA_cntB
#print axioms Found.Pnp2714.cand_core
