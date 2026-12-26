/-
  T330 piece 2737. found/Pnp2737 -- H67 path (i), piece K6f-20c: the threshold wires of one candidate, value wires.
  The gadgets of Pnp2713 rebuilt on value-wire questions (Pnp2736.qEV): chR, thrC, thrO, seqC, outW over point records
  (point wires, value wire). If the value wires carry the table values, the threshold wires decide the hitZ thresholds
  at every hash length m < M (seq_valV, the value-wire form of Pnp2728.seq_valL).
    * chR, thrC, thrO, seqC, outW, thr_preV, seq_valV.
  CIC dependence: none.
-/
import found.Pnp2736
namespace Found.Pnp2737
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2694 (idx)
open Found.Pnp2696 (V RB QF)
open Found.Pnp2699 (ptF prF)
open Found.Pnp2700 (hInF rbL)
open Found.Pnp2702 (cntA rowsF)
open Found.Pnp2703 (chain)
open Found.Pnp2591 (wcnt)
open Found.Pnp2736 (qEV)
open Found.Pnp2705 (ansF)

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (W : List (Prod (List Nat) Nat))
  (ps : List (List Bool)) (y : List Bool) (g : Nat -> List (List Bool)) (hh : Nat) (G0 : Circ)

/-- The chain of query gadgets of round step m on C1. -/
def chR (m : Nat) (C1 : Circ) : Prod Circ (List Nat) :=
  chain (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1 (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2
    (qEV l L n m W) C1 (g m)

/-- Threshold gadget m on C1. -/
def thrC (m : Nat) (C1 : Circ) : Circ :=
  (chR n L l f Cf W ps y g m C1).1 ++
    rowsF (chR n L l f Cf W ps y g m C1).1.length (hh + 1) (ansF (chR n L l f Cf W ps y g m C1).2) (g m).length

/-- Its threshold wire. -/
def thrO (m : Nat) (C1 : Circ) : Nat :=
  (chR n L l f Cf W ps y g m C1).1.length + (g m).length * (hh + 1) + hh

/-- The gadgets one after another. -/
def seqC : Nat -> Circ
  | 0 => G0
  | m + 1 => thrC n L l f Cf W ps y g hh m (seqC m)

def outW (j : Nat) : Nat := thrO n L l f Cf W ps y g hh j (seqC n L l f Cf W ps y g hh G0 j)

theorem thr_preV (x : Nat -> Bool) (m : Nat) (C1 : Circ) (ho : (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 <
      (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length) :
    (Exists fun rest => evalC x (thrC n L l f Cf W ps y g hh m C1) = evalC x C1 ++ rest) /\
    thrO n L l f Cf W ps y g hh m C1 < (evalC x (thrC n L l f Cf W ps y g hh m C1)).length := by
  unfold thrC thrO
  generalize hR : chR n L l f Cf W ps y g m C1 = R
  have hlt : forall p, List.Mem p R.2 -> p < R.1.length := by
    rw [<- hR]; exact Found.Pnp2703.chain_lt _ _ _ ho (g m) C1
  have hpre : Exists fun rest => evalC x R.1 = evalC x C1 ++ rest := by
    rw [<- hR]; exact Found.Pnp2703.chain_pre x _ _ _ (g m) C1
  rw [Found.Pnp679.evalC_app]
  have hinv := Found.Pnp2702.rows_val x (evalC x R.1) R.1.length (hh + 1) (ansF R.2) (Found.Pnp2697.len_evalC x R.1)
    (Found.Pnp2705.rb_ansF R.1.length R.2 hlt) (g m).length
  obtain ⟨⟨r2, hr2⟩, hlen, _⟩ := hinv
  obtain ⟨r1, hr1⟩ := hpre
  refine ⟨⟨r1 ++ r2, by rw [hr2, hr1, Found.Owf140.app_assoc']⟩, ?_⟩
  rw [hlen]
  have e : R.1.length + ((g m).length + 1) * (hh + 1) = (R.1.length + (g m).length * (hh + 1) + hh) + 1 := by
    generalize R.1.length = A
    generalize (g m).length = B
    lib_nat
  rw [e]
  exact Nat.lt_succ_self _

/-- **The threshold wires of one candidate.** -/
theorem seq_valV (M : Nat) (hC : forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y)) (x : Nat -> Bool)
    (hWK : forall p, List.Mem p W -> (forall w, List.Mem w p.1 -> w < G0.length) /\ p.2 < G0.length)
    (hv : forall p, List.Mem p W -> rdV x (evalC x G0) (.inr p.2) = f (mapL (evV (rdV x (evalC x G0))) (ptF p.1)))
    (hP : W.map (fun p => mapL (evV (rdV x (evalC x G0))) (ptF p.1)) = ps ++ [y])
    (ho : forall m, m < M -> (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) :
    forall m, m ≤ M -> (Exists fun rest => evalC x (seqC n L l f Cf W ps y g hh G0 m) = evalC x G0 ++ rest) /\
      (forall j, j < m -> outW n L l f Cf W ps y g hh G0 j < (evalC x (seqC n L l f Cf W ps y g hh G0 m)).length /\
        rdW (evalC x (seqC n L l f Cf W ps y g hh G0 m)) (outW n L l f Cf W ps y g hh G0 j) =
          Nat.ble hh (wcnt (Found.Pnp2644.hitZ j (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L (ps, y))) (g j)))
  | 0, _ => ⟨⟨[], (Found.Owf125.app_nil' _).symm⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | m + 1, hm => by
    obtain ⟨⟨r0, hr0⟩, hold⟩ := seq_valV M hC x hWK hv hP ho hT m (Nat.le_of_succ_le hm)
    generalize hS : seqC n L l f Cf W ps y g hh G0 m = S at hr0 hold
    have hS1 : seqC n L l f Cf W ps y g hh G0 (m + 1) = thrC n L l f Cf W ps y g hh m S := by
      rw [<- hS]; rfl
    obtain ⟨⟨r1, hr1⟩, hout⟩ := thr_preV n L l f Cf W ps y g hh x m S (ho m hm)
    rw [hS1]
    refine ⟨⟨r0 ++ r1, by rw [hr1, hr0, Found.Owf140.app_assoc']⟩, ?_⟩
    intro j hj
    cases Nat.lt_or_ge j m with
    | inl hl =>
      obtain ⟨hlt, hv0⟩ := hold j hl
      refine ⟨Nat.lt_of_lt_of_le hlt ?_, ?_⟩
      · rw [hr1, Found.Pnp2621.len_app']; exact Nat.le_add_right _ _
      · rw [hr1, Found.Pnp679.nthW_app _ _ _ hlt]; exact hv0
    | inr hg =>
      have ej : j = m := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      rw [ej]
      have hoW : outW n L l f Cf W ps y g hh G0 m = thrO n L l f Cf W ps y g hh m S := by
        rw [<- hS]; rfl
      rw [hoW]
      refine ⟨hout, ?_⟩
      have hG : G0.length ≤ S.length := by
        rw [<- Found.Pnp2697.len_evalC x G0, <- Found.Pnp2697.len_evalC x S, hr0, Found.Pnp2621.len_app']
        exact Nat.le_add_right _ _
      have hpt : forall p, List.Mem p W -> mapL (evV (rdV x (evalC x S))) (ptF p.1) = mapL (evV (rdV x (evalC x G0))) (ptF p.1) := by
        intro p hp
        rw [hr0]
        exact Found.Pnp2712.read_ext x (evalC x G0) r0 p.1 (fun w hw => by rw [Found.Pnp2697.len_evalC]; exact (hWK p hp).1 w hw)
      have hP' : W.map (fun p => mapL (evV (rdV x (evalC x S))) (ptF p.1)) = ps ++ [y] := by
        rw [<- hP]
        exact Found.Pnp2712.map_ext_mem _ _ W hpt
      have hv' : forall p, List.Mem p W -> rdV x (evalC x S) (.inr p.2) = f (mapL (evV (rdV x (evalC x S))) (ptF p.1)) := by
        intro p hp
        rw [hpt p hp, <- hv p hp]
        show rdW (evalC x S) p.2 = rdW (evalC x G0) p.2
        rw [hr0]
        exact Found.Pnp679.nthW_app _ _ _ (by rw [Found.Pnp2697.len_evalC]; exact (hWK p hp).2)
      exact Found.Pnp2736.thr_gadV n L l m f Cf x S W
        (fun p hp => ⟨fun w hw => Nat.lt_of_lt_of_le ((hWK p hp).1 w hw) hG, Nat.lt_of_lt_of_le (hWK p hp).2 hG⟩)
        hv' ps y (hC m hm) hP' (ho m hm) (g m) (hT m) hh
end

end Found.Pnp2737

#print axioms Found.Pnp2737.thr_preV
#print axioms Found.Pnp2737.seq_valV
