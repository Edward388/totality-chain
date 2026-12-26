/-
  T330 piece 2729. found/Pnp2729 -- H67 path (i), piece K6f-18c: a candidate and all candidates, locally.
  The local forms of Pnp2714.cand_core and Pnp2717.all_val: the counter spec (Pnp2727.LSpec) and the output wire
  bound are needed only at hash lengths m < M and at the questions (ps, y) of the candidates y, which have length k
  (cand_coreL, all_valL).
    * cand_coreL, all_valL.
  CIC dependence: none.
-/
import found.Pnp2728
namespace Found.Pnp2729
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2591 (wcnt)
open Found.Pnp2646 (cntB)
open Found.Pnp2696 (V RB)
open Found.Pnp2702 (rowsF cntA)
open Found.Pnp2713 (seqC outW)
open Found.Pnp2696 (V)
open Found.Pnp2702 (rowsF)
open Found.Pnp2711 (cstC rngC)
open Found.Pnp2713 (seqC)
open Found.Pnp2714 (candC)
open Found.Pnp2716 (cntV)
open Found.Pnp2591 (wcnt)
open Found.Pnp2713 (outW)
open Found.Pnp2714 (ansW cntA_cntB cntA_lt)
open Found.Pnp2717 (allC candOf baseOf len_rowsF)

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat) (W : List (List Nat))
  (ps : List (List Bool)) (y : List Bool) (g : Nat -> List (List Bool)) (hh : Nat) (G0 : Circ) (M : Nat)

theorem cand_coreL (hC : forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y)) (x : Nat -> Bool)
    (hWk : forall ws, List.Mem ws W -> ws.length = k)
    (hWK : forall ws, List.Mem ws W -> forall w, List.Mem w ws -> w < G0.length)
    (hx : forall z : List Bool, z.length = k -> x (base + Found.Pnp2694.idx z) = f z)
    (hP : W.map (Found.Pnp2712.readW x (evalC x G0)) = ps ++ [y])
    (ho : forall m, m < M -> (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) :
    (Exists fun rest => evalC x (candC n L l f Cf k base W ps y g hh G0 M) = evalC x G0 ++ rest) /\
    forall j, j < M + 1 ->
      rdW (evalC x (candC n L l f Cf k base W ps y g hh G0 M))
          ((seqC n L l f Cf k base W ps y g hh G0 M).length + M * (M + 1) + j) =
        Nat.ble j (cntB (fun m => Nat.ble hh (wcnt (Found.Pnp2644.hitZ m (l * L + 1)
          (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L (ps, y))) (g m))) M) := by
  obtain ⟨⟨r0, hr0⟩, hval⟩ := Found.Pnp2728.seq_valL n L l f Cf k base W ps y g hh G0 M hC x hWk hWK hx hP ho hT M (Nat.le_refl M)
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

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat) (W0 : List (List Nat))
  (ps : List (List Bool)) (g : Nat -> List (List Bool)) (hh M : Nat)

theorem all_valL (hC : forall (y : List Bool), y.length = k -> forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y))
    (x : Nat -> Bool) (C0 : Circ)
    (hWk : forall ws, List.Mem ws W0 -> ws.length = k)
    (hWK : forall ws, List.Mem ws W0 -> forall w, List.Mem w ws -> w < C0.length)
    (hx : forall z : List Bool, z.length = k -> x (base + Found.Pnp2694.idx z) = f z)
    (hP : W0.map (Found.Pnp2712.readW x (evalC x C0)) = ps)
    (ho : forall (y : List Bool), y.length = k -> forall m, m < M -> (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) :
    forall (ys : List (List Bool)) (C : Circ), (Exists fun rest => evalC x C = evalC x C0 ++ rest) ->
      (forall y, List.Mem y ys -> y.length = k) ->
      (Exists fun rest => evalC x (allC n L l f Cf k base W0 ps g hh M ys C).1 = evalC x C ++ rest) /\
      (allC n L l f Cf k base W0 ps g hh M ys C).2.map Prod.snd = ys /\
      (forall p, List.Mem p (allC n L l f Cf k base W0 ps g hh M ys C).2 -> forall j, j < M + 1 ->
        p.1 + j < (evalC x (allC n L l f Cf k base W0 ps g hh M ys C).1).length /\
        rdW (evalC x (allC n L l f Cf k base W0 ps g hh M ys C).1) (p.1 + j) = Nat.ble j (cntV n L l M hh f g ps p.2))
  | [], C, _, _ => ⟨⟨[], (Found.Owf125.app_nil' _).symm⟩, rfl, fun _ h => nomatch h⟩
  | y :: ys, C, ⟨r0, hr0⟩, hyk => by
    have hl0 : (evalC x C0).length = C0.length := Found.Pnp2697.len_evalC x C0
    have hlC : C0.length ≤ C.length := by
      rw [<- hl0, <- Found.Pnp2697.len_evalC x C, hr0, Found.Pnp2621.len_app']; exact Nat.le_add_right _ _
    have hWC : forall ws, List.Mem ws W0 -> forall w, List.Mem w ws -> w < C.length :=
      fun ws hws w hw => Nat.lt_of_lt_of_le (hWK ws hws w hw) hlC
    have hPC : W0.map (Found.Pnp2712.readW x (evalC x C)) = ps := by
      rw [<- hP, hr0]
      exact Found.Pnp2712.map_ext_mem _ _ W0 (fun ws hws => Found.Pnp2712.read_ext x (evalC x C0) r0 ws
        (fun w hw => by rw [hl0]; exact hWK ws hws w hw))
    have hPy := Found.Pnp2712.pts_wires x C W0 ps y hPC hWC
    have hcore := cand_coreL n L l f Cf k base (W0 ++ [rngC C.length y]) ps y g hh (C ++ cstC y) M (hC y (hyk y (.head _))) x
      (Found.Pnp2712.pts_len C W0 y k hWk (hyk y (.head _))) (Found.Pnp2712.pts_lt C W0 y hWC) hx hPy (ho y (hyk y (.head _))) hT
    obtain ⟨⟨r1, hr1⟩, hv⟩ := hcore
    have hD : candOf n L l f Cf k base W0 ps g hh M C y =
        candC n L l f Cf k base (W0 ++ [rngC C.length y]) ps y g hh (C ++ cstC y) M := rfl
    have hpreD : Exists fun rest => evalC x (candOf n L l f Cf k base W0 ps g hh M C y) = evalC x C ++ rest := by
      refine ⟨y ++ r1, ?_⟩
      rw [hD, hr1, Found.Pnp2711.eval_cst, Found.Owf140.app_assoc']
    obtain ⟨r2, hr2⟩ := hpreD
    have ih := all_valL hC x C0 hWk hWK hx hP ho hT ys (candOf n L l f Cf k base W0 ps g hh M C y)
      ⟨r0 ++ r2, by rw [hr2, hr0, Found.Owf140.app_assoc']⟩ (fun y' hy' => hyk y' (.tail _ hy'))
    obtain ⟨⟨r3, hr3⟩, hmap, hall⟩ := ih
    generalize hF : allC n L l f Cf k base W0 ps g hh M ys (candOf n L l f Cf k base W0 ps g hh M C y) = F at hr3 hmap hall
    have hF1 : allC n L l f Cf k base W0 ps g hh M (y :: ys) C = (F.1, (baseOf n L l f Cf k base W0 ps g hh M C y, y) :: F.2) := by
      rw [<- hF]; rfl
    rw [hF1]
    refine ⟨⟨r2 ++ r3, by rw [hr3, hr2, Found.Owf140.app_assoc']⟩, congrArg (y :: ·) hmap, ?_⟩
    intro p hp j hj
    cases hp with
    | tail _ hp' => exact hall p hp' j hj
    | head =>
      generalize hS : (seqC n L l f Cf k base (W0 ++ [rngC C.length y]) ps y g hh (C ++ cstC y) M).length = sl at hv
      have hb : baseOf n L l f Cf k base W0 ps g hh M C y = sl + M * (M + 1) := by
        unfold baseOf; rw [hS]
      have hlenD : (evalC x (candOf n L l f Cf k base W0 ps g hh M C y)).length = sl + (M + 1) * (M + 1) := by
        rw [Found.Pnp2697.len_evalC, hD]
        unfold candC
        rw [Found.Pnp2621.len_app', len_rowsF, hS]
      have hlt : sl + M * (M + 1) + j < (evalC x (candOf n L l f Cf k base W0 ps g hh M C y)).length := by
        rw [hlenD]
        have e : sl + (M + 1) * (M + 1) = sl + M * (M + 1) + (M + 1) := by
          generalize sl = A
          lib_nat
        rw [e]
        exact Nat.add_lt_add_left hj _
      show baseOf n L l f Cf k base W0 ps g hh M C y + j < _ /\ rdW _ (baseOf n L l f Cf k base W0 ps g hh M C y + j) = _
      rw [hb, hr3]
      refine ⟨Nat.lt_of_lt_of_le hlt (by rw [Found.Pnp2621.len_app']; exact Nat.le_add_right _ _), ?_⟩
      rw [Found.Pnp679.nthW_app _ _ _ hlt, hD]
      exact hv j hj
end

end Found.Pnp2729

#print axioms Found.Pnp2729.cand_coreL
#print axioms Found.Pnp2729.all_valL
