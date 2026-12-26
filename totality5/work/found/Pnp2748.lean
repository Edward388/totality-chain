/-
  T330 piece 2748. found/Pnp2748 -- H67 path (i), piece K6f-20g3: the size of the value-wire rounds.
  A value-wire round (Pnp2743.roundP) is the candidates' counts (Pnp2747.all_sizeV), the selection, the copy of the
  chosen point and one value gate, the multiplexer mxI (n + 1), of at most 3 2^(n+1) gates (vgF_le). So a round
  adds at most RcV = (|ys| + 1)(n + 2 + M G + (M + 1) 3 (M + 1)) + |ys| (3 M + 1 + 4 (M + 1) + 4 (n + 1)) + (n + 1)
  + 3 2^(n+1) (round_sizeV), and t rounds add at most t RcV (iter_sizeV). The table multiplexer appears once per
  round, not once per gadget question as in Pnp2733.
    * gates_ptF0, vgF_size', vgF_le, round_sizeV, iter_sizeV.
  CIC dependence: none.
-/
import found.Pnp2747
namespace Found.Pnp2748
set_option autoImplicit false
open Found.Pnp314 (FmV gatesV)
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2696 (V)
open Found.Pnp2699 (ptF)
open Found.Pnp2711 (cstC rngC)
open Found.Pnp2726 (len_app1)

theorem gates_ptF0 : forall (ws : List Nat) (y : V), List.Mem y (ptF ws) -> gatesV y = 0
  | [], _, h => nomatch h
  | _ :: ws, y, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact gates_ptF0 ws y h'

theorem vgF_size' (n base K : Nat) :
    sizeC (Found.Pnp2743.vgF n base K) = gatesV (Found.Pnp2694.mxI (n + 1) base (ptF (rngC K (Found.Pnp2654.zs (n + 1))))) + 1 := rfl

theorem vgF_le (n base K : Nat) :
    gatesV (Found.Pnp2694.mxI (n + 1) base (ptF (rngC K (Found.Pnp2654.zs (n + 1))))) + 1 ≤ 3 * 2 ^ (n + 1) := by
  have hl : (ptF (rngC K (Found.Pnp2654.zs (n + 1)))).length = n + 1 := by
    rw [Found.Pnp2699.len_ptF, Found.Pnp2711.len_rngC, Found.Pnp2722.len_zs]
  have h := Found.Pnp2694.gates_mxI (n + 1) base _ hl (gates_ptF0 _)
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_succ_of_le (Nat.le_succ 1)) _) h

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
  (g : Nat -> List (List Bool)) (hh M G Wb : Nat)
  (hG : forall (W : List (Prod (List Nat) Nat)) (ps : List (List Bool)) (y : List Bool) (m : Nat) (C1 : Circ),
    (forall p, List.Mem p W -> p.1.length = n + 1) -> W.length ≤ Wb -> m < M ->
    sizeC (Found.Pnp2737.thrC n L l f Cf W ps y g hh m C1) ≤ sizeC C1 + G)
include hG

variable (y1 : List Bool) (ys : List (List Bool)) (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1)
include hyk

theorem round_sizeV (C : Circ) (Ws : List (Prod (List Nat) Nat)) (hWs : forall p, List.Mem p Ws -> p.1.length = n + 1)
    (hWb : Ws.length + 1 ≤ Wb) :
    sizeC (Found.Pnp2743.roundP n L l f Cf base g hh M y1 ys C Ws) ≤
      sizeC C + ((ys.length + 1) * (n + 2 + (M * G + (M + 1) * (3 * (M + 1)))) +
        ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) + 3 * 2 ^ (n + 1)) := by
  unfold Found.Pnp2743.roundP Found.Pnp2741.roundC Found.Pnp2741.roundB
  rw [Found.Pnp2693.size_app, vgF_size' n base, Found.Pnp2693.size_app, Found.Pnp2693.size_app,
    Found.Pnp2723.copy_size (n + 1) _ (Found.Pnp2723.sel_gates M (n + 1) _ _ _ _ _ _ (fun _ => rfl))]
  have hA := Found.Pnp2747.all_sizeV n L l f Cf base g hh M G Wb hG Ws hWs hWb (Found.Pnp2722.dps n Ws.length) (y1 :: ys) C hyk
  have hS := Found.Pnp2710.sel_size M (n + 1)
    (Found.Pnp2718.UYp M (Found.Pnp2740.allC n L l f Cf base Ws (Found.Pnp2722.dps n Ws.length) g hh M (y1 :: ys) C).1.length)
    Found.Pnp2718.YBp
    (Found.Pnp2723.uy_gates M (Found.Pnp2740.allC n L l f Cf base Ws (Found.Pnp2722.dps n Ws.length) g hh M (y1 :: ys) C).1.length)
    (Found.Pnp2740.allC n L l f Cf base Ws (Found.Pnp2722.dps n Ws.length) g hh M ys
      (Found.Pnp2740.candOf n L l f Cf base Ws (Found.Pnp2722.dps n Ws.length) g hh M C y1)).2
    (Found.Pnp2740.allC n L l f Cf base Ws (Found.Pnp2722.dps n Ws.length) g hh M (y1 :: ys) C).1.length
    (Found.Pnp2718.UYp M (Found.Pnp2740.allC n L l f Cf base Ws (Found.Pnp2722.dps n Ws.length) g hh M (y1 :: ys) C).1.length
      (Found.Pnp2740.baseOf n L l f Cf base Ws (Found.Pnp2722.dps n Ws.length) g hh M C y1, y1))
    (fun i => FmV.cst (Found.Pnp2718.bitAt y1 i))
    (Found.Pnp2723.uy_gates M _ _) (fun _ => rfl)
  rw [Found.Pnp2747.allC_lenV] at hS
  have key : forall A S0 : Nat, A ≤ sizeC C + (ys.length + 1) * (n + 2 + (M * G + (M + 1) * (3 * (M + 1)))) ->
      S0 ≤ ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) ->
      A + S0 + (n + 1) + 3 * 2 ^ (n + 1) ≤ sizeC C + ((ys.length + 1) * (n + 2 + (M * G + (M + 1) * (3 * (M + 1)))) +
        ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) + 3 * 2 ^ (n + 1)) := by
    intro A S0 h1 h2
    have e : sizeC C + ((ys.length + 1) * (n + 2 + (M * G + (M + 1) * (3 * (M + 1)))) +
          ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) + 3 * 2 ^ (n + 1)) =
        sizeC C + (ys.length + 1) * (n + 2 + (M * G + (M + 1) * (3 * (M + 1)))) +
          ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) + 3 * 2 ^ (n + 1) := by
      generalize sizeC C = P
      generalize (ys.length + 1) * (n + 2 + (M * G + (M + 1) * (3 * (M + 1)))) = Q
      generalize ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) = Z
      lib_nat
    rw [e]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h1 h2) _) _
  exact Nat.le_trans (Nat.add_le_add_left (vgF_le n base _) _) (key _ _ hA hS)

/-- **t rounds' size, gadget bound below M only.** -/
theorem iter_sizeV : forall (t : Nat) (C : Circ) (Ws : List (Prod (List Nat) Nat)), (forall p, List.Mem p Ws -> p.1.length = n + 1) ->
    Ws.length + t ≤ Wb ->
    sizeC (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t C Ws).1 ≤
      sizeC C + t * ((ys.length + 1) * (n + 2 + (M * G + (M + 1) * (3 * (M + 1)))) +
        ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) + 3 * 2 ^ (n + 1))
  | 0, _, _, _, _ => Nat.le_add_right _ _
  | t + 1, C, Ws, hWs, hWb => by
    show sizeC (Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t (Found.Pnp2743.roundP n L l f Cf base g hh M y1 ys C Ws) _).1 ≤ _
    have hWs' : forall p, List.Mem p (Ws ++ [(rngC (Found.Pnp2741.roundC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length)
        g hh M C y1 ys).length (Found.Pnp2654.zs (n + 1)), (Found.Pnp2741.roundC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length)
        g hh M C y1 ys).length + (n + 1))]) -> p.1.length = n + 1 := by
      intro p hp
      cases Found.Pnp2691.mem_app_inv _ _ _ hp with
      | inl h => exact hWs p h
      | inr h =>
        cases h with
        | head => exact (Found.Pnp2711.len_rngC _ _).trans (Found.Pnp2722.len_zs (n + 1))
        | tail _ h' => exact nomatch h'
    have hWb' : (Ws ++ [(rngC (Found.Pnp2741.roundC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length)
        g hh M C y1 ys).length (Found.Pnp2654.zs (n + 1)), (Found.Pnp2741.roundC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length)
        g hh M C y1 ys).length + (n + 1))]).length + t ≤ Wb := by
      rw [len_app1, Nat.add_assoc, Nat.add_comm 1 t]
      exact hWb
    refine Nat.le_trans (iter_sizeV t _ _ hWs' hWb') ?_
    have h1 := round_sizeV n L l f Cf base g hh M G Wb hG y1 ys hyk C Ws hWs
      (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le t)) _) hWb)
    generalize (ys.length + 1) * (n + 2 + (M * G + (M + 1) * (3 * (M + 1)))) +
        ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) + 3 * 2 ^ (n + 1) = Rc at h1 ⊢
    have e : sizeC C + (t + 1) * Rc = sizeC C + Rc + t * Rc := by
      generalize sizeC C = P
      lib_nat
    rw [e]
    exact Nat.add_le_add_right h1 _
end

end Found.Pnp2748

#print axioms Found.Pnp2748.gates_ptF0
#print axioms Found.Pnp2748.vgF_size'
#print axioms Found.Pnp2748.vgF_le
#print axioms Found.Pnp2748.round_sizeV
#print axioms Found.Pnp2748.iter_sizeV
