/-
  T330 piece 2726. found/Pnp2726 -- H67 path (i), piece K6f-17d: the size of all rounds, with a concrete gadget bound.
  Pnp2723 bounds the rounds with a gadget bound G valid for every point wire list. The concrete bound of
  Pnp2725.thr_G needs the point wire lists to have length n + 1 and at most Wb of them, so the accounting is redone
  with that restriction (seq_sizeR .. round_sizeR): in round r the candidate's wire list has |Ws| + 1 lists. With
  |Ws| + t <= Wb, t rounds cost at most t Rc (iter_sizeR), and with the gadget bound of Pnp2725 plugged in
  (iter_sizeC) the whole circuit of Pnp2722 has size at most sizeC C + t Rc(Gc) with
  Gc = Tb (Wb 3 2^(n+1) + QB + 1 + SC) + (Tb + 1) 3 (hh + 1).
    * len_app1, seq_sizeR, cand_sizeR, all_sizeR, round_sizeR, iter_sizeR, iter_sizeC.
  CIC dependence: none.
-/
import found.Pnp2725
namespace Found.Pnp2726
set_option autoImplicit false
open Found.Pnp314 (FmV gatesV)
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2696 (V)
open Found.Pnp2711 (cstC rngC)
open Found.Pnp2713 (seqC thrC)

theorem len_app1 {A : Type} (l : List A) (a : A) : (l ++ [a]).length = l.length + 1 := Found.Pnp2621.len_app' l [a]

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
  (g : Nat -> List (List Bool)) (hh M G Wb : Nat)
  (hG : forall (W : List (List Nat)) (ps : List (List Bool)) (y : List Bool) (m : Nat) (C1 : Circ),
    (forall ws, List.Mem ws W -> ws.length = n + 1) -> W.length ≤ Wb ->
    sizeC (thrC n L l f Cf (n + 1) base W ps y g hh m C1) ≤ sizeC C1 + G)
include hG

theorem seq_sizeR (W : List (List Nat)) (hW : forall ws, List.Mem ws W -> ws.length = n + 1) (hWb : W.length ≤ Wb)
    (ps : List (List Bool)) (y : List Bool) (G0 : Circ) :
    forall m, sizeC (seqC n L l f Cf (n + 1) base W ps y g hh G0 m) ≤ sizeC G0 + m * G
  | 0 => Nat.le_add_right _ _
  | m + 1 => by
    show sizeC (thrC n L l f Cf (n + 1) base W ps y g hh m (seqC n L l f Cf (n + 1) base W ps y g hh G0 m)) ≤ _
    have e : sizeC G0 + (m + 1) * G = sizeC G0 + m * G + G := by lib_nat
    rw [e]
    exact Nat.le_trans (hG W ps y m _ hW hWb) (Nat.add_le_add_right (seq_sizeR W hW hWb ps y G0 m) G)

theorem cand_sizeR (W : List (List Nat)) (hW : forall ws, List.Mem ws W -> ws.length = n + 1) (hWb : W.length ≤ Wb)
    (ps : List (List Bool)) (y : List Bool) (G0 : Circ) :
    sizeC (Found.Pnp2714.candC n L l f Cf (n + 1) base W ps y g hh G0 M) ≤ sizeC G0 + (M * G + (M + 1) * (3 * (M + 1))) := by
  unfold Found.Pnp2714.candC
  rw [Found.Pnp2693.size_app, <- Nat.add_assoc]
  apply Nat.add_le_add (seq_sizeR n L l f Cf base g hh G Wb hG W hW hWb ps y G0 M)
  apply Found.Pnp2702.size_rows
  intro i
  unfold Found.Pnp2714.ansW
  cases Nat.blt i M <;> rfl

theorem all_sizeR (W0 : List (List Nat)) (hW0 : forall ws, List.Mem ws W0 -> ws.length = n + 1) (hWb : W0.length + 1 ≤ Wb)
    (ps : List (List Bool)) :
    forall (ys : List (List Bool)) (C : Circ), (forall y, List.Mem y ys -> y.length = n + 1) ->
      sizeC (Found.Pnp2717.allC n L l f Cf (n + 1) base W0 ps g hh M ys C).1 ≤
        sizeC C + ys.length * (n + 1 + (M * G + (M + 1) * (3 * (M + 1))))
  | [], _, _ => Nat.le_add_right _ _
  | y :: ys, C, hy => by
    show sizeC (Found.Pnp2717.allC n L l f Cf (n + 1) base W0 ps g hh M ys
      (Found.Pnp2717.candOf n L l f Cf (n + 1) base W0 ps g hh M C y)).1 ≤ _
    have h1 := all_sizeR W0 hW0 hWb ps ys (Found.Pnp2717.candOf n L l f Cf (n + 1) base W0 ps g hh M C y)
      (fun y' h => hy y' (.tail _ h))
    have h2 : sizeC (Found.Pnp2717.candOf n L l f Cf (n + 1) base W0 ps g hh M C y) ≤
        sizeC C + (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) := by
      have := cand_sizeR n L l f Cf base g hh M G Wb hG (W0 ++ [rngC C.length y])
        (Found.Pnp2712.pts_len C W0 y (n + 1) hW0 (hy y (.head _))) (by rw [len_app1]; exact hWb) ps y (C ++ cstC y)
      rw [Found.Pnp2693.size_app, Found.Pnp2723.cstC_size, hy y (.head _), Nat.add_assoc] at this
      exact this
    refine Nat.le_trans h1 ?_
    have e : sizeC C + (ys.length + 1) * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) =
        sizeC C + (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) + ys.length * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) := by
      generalize n + 1 + (M * G + (M + 1) * (3 * (M + 1))) = Z
      generalize sizeC C = P
      lib_nat
    show _ ≤ sizeC C + (ys.length + 1) * _
    rw [e]
    exact Nat.add_le_add_right h2 _

variable (y1 : List Bool) (ys : List (List Bool)) (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1)
include hyk

theorem round_sizeR (C : Circ) (Ws : List (List Nat)) (hWs : forall ws, List.Mem ws Ws -> ws.length = n + 1)
    (hWb : Ws.length + 1 ≤ Wb) :
    sizeC (Found.Pnp2722.roundP n L l f Cf base g hh M y1 ys C Ws) ≤
      sizeC C + ((ys.length + 1) * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) +
        ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1)) := by
  unfold Found.Pnp2722.roundP Found.Pnp2718.roundC Found.Pnp2718.roundB
  rw [Found.Pnp2693.size_app, Found.Pnp2693.size_app,
    Found.Pnp2723.copy_size (n + 1) _ (Found.Pnp2723.sel_gates M (n + 1) _ _ _ _ _ _ (fun _ => rfl))]
  have hA := all_sizeR n L l f Cf base g hh M G Wb hG Ws hWs hWb (Found.Pnp2722.dps n Ws.length) (y1 :: ys) C hyk
  have hS := Found.Pnp2710.sel_size M (n + 1)
    (Found.Pnp2718.UYp M (Found.Pnp2717.allC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M (y1 :: ys) C).1.length)
    Found.Pnp2718.YBp
    (Found.Pnp2723.uy_gates M (Found.Pnp2717.allC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M (y1 :: ys) C).1.length)
    (Found.Pnp2717.allC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M ys
      (Found.Pnp2717.candOf n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M C y1)).2
    (Found.Pnp2717.allC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M (y1 :: ys) C).1.length
    (Found.Pnp2718.UYp M (Found.Pnp2717.allC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M (y1 :: ys) C).1.length
      (Found.Pnp2717.baseOf n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M C y1, y1))
    (fun i => FmV.cst (Found.Pnp2718.bitAt y1 i))
    (Found.Pnp2723.uy_gates M _ _) (fun _ => rfl)
  rw [Found.Pnp2723.allC_len] at hS
  have key : forall A S0 : Nat, A ≤ sizeC C + (ys.length + 1) * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) ->
      S0 ≤ ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) ->
      A + S0 + (n + 1) ≤ sizeC C + ((ys.length + 1) * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) +
        ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1)) := by
    intro A S0 h1 h2
    have e : sizeC C + ((ys.length + 1) * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) +
          ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1)) =
        sizeC C + (ys.length + 1) * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) +
          ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) := by
      generalize sizeC C = P
      generalize (ys.length + 1) * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) = Q
      generalize ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) = Z
      lib_nat
    rw [e]
    exact Nat.add_le_add_right (Nat.add_le_add h1 h2) _
  exact key _ _ hA hS

/-- **t rounds' size, with the point wire restriction.** -/
theorem iter_sizeR : forall (t : Nat) (C : Circ) (Ws : List (List Nat)), (forall ws, List.Mem ws Ws -> ws.length = n + 1) ->
    Ws.length + t ≤ Wb ->
    sizeC (Found.Pnp2722.iterC n L l f Cf base g hh M y1 ys t C Ws).1 ≤
      sizeC C + t * ((ys.length + 1) * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) +
        ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1))
  | 0, _, _, _, _ => Nat.le_add_right _ _
  | t + 1, C, Ws, hWs, hWb => by
    show sizeC (Found.Pnp2722.iterC n L l f Cf base g hh M y1 ys t (Found.Pnp2722.roundP n L l f Cf base g hh M y1 ys C Ws) _).1 ≤ _
    have hWs' : forall ws, List.Mem ws (Ws ++ [rngC (Found.Pnp2718.roundC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length)
        g hh M C y1 ys).length (Found.Pnp2654.zs (n + 1))]) -> ws.length = n + 1 := by
      intro ws hws
      cases Found.Pnp2691.mem_app_inv _ _ _ hws with
      | inl h => exact hWs ws h
      | inr h =>
        cases h with
        | head => exact (Found.Pnp2711.len_rngC _ _).trans (Found.Pnp2722.len_zs (n + 1))
        | tail _ h' => exact nomatch h'
    have hWb' : (Ws ++ [rngC (Found.Pnp2718.roundC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length)
        g hh M C y1 ys).length (Found.Pnp2654.zs (n + 1))]).length + t ≤ Wb := by
      rw [len_app1, Nat.add_assoc, Nat.add_comm 1 t]
      exact hWb
    refine Nat.le_trans (iter_sizeR t _ _ hWs' hWb') ?_
    have h1 := round_sizeR n L l f Cf base g hh M G Wb hG y1 ys hyk C Ws hWs
      (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le t)) _) hWb)
    generalize (ys.length + 1) * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) +
        ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) = Rc at h1 ⊢
    have e : sizeC C + (t + 1) * Rc = sizeC C + Rc + t * Rc := by
      generalize sizeC C = P
      lib_nat
    rw [e]
    exact Nat.add_le_add_right h1 _
end

end Found.Pnp2726

#print axioms Found.Pnp2726.len_app1
#print axioms Found.Pnp2726.seq_sizeR
#print axioms Found.Pnp2726.cand_sizeR
#print axioms Found.Pnp2726.all_sizeR
#print axioms Found.Pnp2726.round_sizeR
#print axioms Found.Pnp2726.iter_sizeR
