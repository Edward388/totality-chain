/-
  T330 piece 2723. found/Pnp2723 -- H67 path (i), piece K6f-17a: the size of all rounds.
  With G a bound on what one threshold gadget adds (hG, from Pnp2706.thr_size), the pieces of a round add at most:
  M G for the gadgets of a candidate (seq_size), (M + 1) 3 (M + 1) for its counter rows, |y| = k for its constant
  wires (cand_size, cstC_size), so a candidate costs Cc = k + M G + (M + 1) 3 (M + 1) (all_size); the selection
  costs |ys| (3 M + 1 + 4 (M + 1) + 4 k) (Pnp2710.sel_size, its formulas are single wires: sel_gates) and the copy
  k gates (copy_size). So a round costs at most Rc = (|ys| + 1) Cc + |ys| Sc + (n + 1) (round_size) and t rounds at
  most t Rc (iter_size).
    * cstC_size, copy_size, uy_gates, sel_gates, allC_len, seq_size, cand_size, all_size, round_size, iter_size.
  CIC dependence: none.
-/
import found.Pnp2722
namespace Found.Pnp2723
set_option autoImplicit false
open Found.Pnp314 (FmV gatesV)
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2696 (V)
open Found.Pnp2709 (sel cntW bitW)
open Found.Pnp2711 (cstC rngC)
open Found.Pnp2713 (seqC thrC)
open Found.Pnp2720 (ofF copyC)

theorem cstC_size : forall y : List Bool, sizeC (cstC y) = y.length
  | [] => rfl
  | _ :: y => by
    show 0 + 1 + sizeC (cstC y) = y.length + 1
    rw [cstC_size y, Nat.zero_add, Nat.add_comm]

theorem copy_size : forall (k : Nat) (B : Nat -> V), (forall i, gatesV (B i) = 0) -> sizeC (copyC B k) = k
  | 0, _, _ => rfl
  | k + 1, B, hB => by
    show gatesV (B 0) + 1 + sizeC (copyC (fun i => B (i + 1)) k) = k + 1
    rw [hB 0, copy_size k (fun i => B (i + 1)) (fun i => hB (i + 1)), Nat.zero_add, Nat.add_comm]

theorem uy_gates (M K : Nat) (p : Prod Nat (List Bool)) (j : Nat) : gatesV (Found.Pnp2718.UYp M K p j) = 0 := by
  unfold Found.Pnp2718.UYp
  cases Nat.blt j (M + 1) && Nat.blt (p.1 + j) K <;> rfl

theorem sel_gates {X : Type} (M k : Nat) (UY : X -> Nat -> V) (YB : X -> Nat -> Bool) :
    forall (ys : List X) (K : Nat) (ub pb : Nat -> V), (forall i, gatesV (pb i) = 0) ->
      forall i, gatesV ((sel M k UY YB K ub pb ys).2.2 i) = 0
  | [], _, _, _, hp => hp
  | _ :: ys, K, _, _, _ => sel_gates M k UY YB ys (K + 1 + (M + 1) + k) (cntW M K) (bitW M k K) (Found.Pnp2710.gates_bitW M k K)

theorem allC_len (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat) (W0 : List (List Nat))
    (ps : List (List Bool)) (g : Nat -> List (List Bool)) (hh M : Nat) :
    forall (ys : List (List Bool)) (C : Circ), (Found.Pnp2717.allC n L l f Cf k base W0 ps g hh M ys C).2.length = ys.length
  | [], _ => rfl
  | _ :: ys, _ => congrArg (· + 1) (allC_len n L l f Cf k base W0 ps g hh M ys _)

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat)
  (g : Nat -> List (List Bool)) (hh M G : Nat)
  (hG : forall (W : List (List Nat)) (ps : List (List Bool)) (y : List Bool) (m : Nat) (C1 : Circ),
    sizeC (thrC n L l f Cf k base W ps y g hh m C1) ≤ sizeC C1 + G)
include hG

theorem seq_size (W : List (List Nat)) (ps : List (List Bool)) (y : List Bool) (G0 : Circ) :
    forall m, sizeC (seqC n L l f Cf k base W ps y g hh G0 m) ≤ sizeC G0 + m * G
  | 0 => Nat.le_add_right _ _
  | m + 1 => by
    show sizeC (thrC n L l f Cf k base W ps y g hh m (seqC n L l f Cf k base W ps y g hh G0 m)) ≤ _
    have e : sizeC G0 + (m + 1) * G = sizeC G0 + m * G + G := by lib_nat
    rw [e]
    exact Nat.le_trans (hG W ps y m _) (Nat.add_le_add_right (seq_size W ps y G0 m) G)

theorem cand_size (W : List (List Nat)) (ps : List (List Bool)) (y : List Bool) (G0 : Circ) :
    sizeC (Found.Pnp2714.candC n L l f Cf k base W ps y g hh G0 M) ≤ sizeC G0 + (M * G + (M + 1) * (3 * (M + 1))) := by
  unfold Found.Pnp2714.candC
  rw [Found.Pnp2693.size_app, <- Nat.add_assoc]
  apply Nat.add_le_add (seq_size n L l f Cf k base g hh G hG W ps y G0 M)
  apply Found.Pnp2702.size_rows
  intro i
  unfold Found.Pnp2714.ansW
  cases Nat.blt i M <;> rfl

theorem all_size (W0 : List (List Nat)) (ps : List (List Bool)) :
    forall (ys : List (List Bool)) (C : Circ), (forall y, List.Mem y ys -> y.length = k) ->
      sizeC (Found.Pnp2717.allC n L l f Cf k base W0 ps g hh M ys C).1 ≤
        sizeC C + ys.length * (k + (M * G + (M + 1) * (3 * (M + 1))))
  | [], _, _ => Nat.le_add_right _ _
  | y :: ys, C, hy => by
    show sizeC (Found.Pnp2717.allC n L l f Cf k base W0 ps g hh M ys (Found.Pnp2717.candOf n L l f Cf k base W0 ps g hh M C y)).1 ≤ _
    have h1 := all_size W0 ps ys (Found.Pnp2717.candOf n L l f Cf k base W0 ps g hh M C y) (fun y' h => hy y' (.tail _ h))
    have h2 : sizeC (Found.Pnp2717.candOf n L l f Cf k base W0 ps g hh M C y) ≤
        sizeC C + (k + (M * G + (M + 1) * (3 * (M + 1)))) := by
      have := cand_size n L l f Cf k base g hh M G hG (W0 ++ [rngC C.length y]) ps y (C ++ cstC y)
      rw [Found.Pnp2693.size_app, cstC_size, hy y (.head _), Nat.add_assoc] at this
      exact this
    refine Nat.le_trans h1 ?_
    have e : sizeC C + (ys.length + 1) * (k + (M * G + (M + 1) * (3 * (M + 1)))) =
        sizeC C + (k + (M * G + (M + 1) * (3 * (M + 1)))) + ys.length * (k + (M * G + (M + 1) * (3 * (M + 1)))) := by
      generalize k + (M * G + (M + 1) * (3 * (M + 1))) = Z
      generalize sizeC C = P
      lib_nat
    show _ ≤ sizeC C + (ys.length + 1) * _
    rw [e]
    exact Nat.add_le_add_right h2 _
end

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
  (g : Nat -> List (List Bool)) (hh M G : Nat) (y1 : List Bool) (ys : List (List Bool))
  (hG : forall (W : List (List Nat)) (ps : List (List Bool)) (y : List Bool) (m : Nat) (C1 : Circ),
    sizeC (thrC n L l f Cf (n + 1) base W ps y g hh m C1) ≤ sizeC C1 + G)
  (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1)
include hG hyk

/-- **One round's size.** -/
theorem round_size (C : Circ) (Ws : List (List Nat)) :
    sizeC (Found.Pnp2722.roundP n L l f Cf base g hh M y1 ys C Ws) ≤
      sizeC C + ((ys.length + 1) * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) +
        ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1)) := by
  unfold Found.Pnp2722.roundP Found.Pnp2718.roundC Found.Pnp2718.roundB
  rw [Found.Pnp2693.size_app, Found.Pnp2693.size_app,
    copy_size (n + 1) _ (sel_gates M (n + 1) _ _ _ _ _ _ (fun _ => rfl))]
  have hA := all_size n L l f Cf (n + 1) base g hh M G hG Ws (Found.Pnp2722.dps n Ws.length) (y1 :: ys) C hyk
  have hS := Found.Pnp2710.sel_size M (n + 1)
    (Found.Pnp2718.UYp M (Found.Pnp2717.allC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M (y1 :: ys) C).1.length)
    Found.Pnp2718.YBp
    (uy_gates M (Found.Pnp2717.allC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M (y1 :: ys) C).1.length)
    (Found.Pnp2717.allC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M ys
      (Found.Pnp2717.candOf n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M C y1)).2
    (Found.Pnp2717.allC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M (y1 :: ys) C).1.length
    (Found.Pnp2718.UYp M (Found.Pnp2717.allC n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M (y1 :: ys) C).1.length
      (Found.Pnp2717.baseOf n L l f Cf (n + 1) base Ws (Found.Pnp2722.dps n Ws.length) g hh M C y1, y1))
    (fun i => FmV.cst (Found.Pnp2718.bitAt y1 i))
    (uy_gates M _ _) (fun _ => rfl)
  rw [allC_len] at hS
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

/-- **t rounds' size.** -/
theorem iter_size : forall (t : Nat) (C : Circ) (Ws : List (List Nat)),
    sizeC (Found.Pnp2722.iterC n L l f Cf base g hh M y1 ys t C Ws).1 ≤
      sizeC C + t * ((ys.length + 1) * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) +
        ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1))
  | 0, _, _ => Nat.le_add_right _ _
  | t + 1, C, Ws => by
    show sizeC (Found.Pnp2722.iterC n L l f Cf base g hh M y1 ys t (Found.Pnp2722.roundP n L l f Cf base g hh M y1 ys C Ws) _).1 ≤ _
    refine Nat.le_trans (iter_size t _ _) ?_
    have h1 := round_size n L l f Cf base g hh M G y1 ys hG hyk C Ws
    generalize (ys.length + 1) * (n + 1 + (M * G + (M + 1) * (3 * (M + 1)))) +
        ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) = Rc at h1 ⊢
    have e : sizeC C + (t + 1) * Rc = sizeC C + Rc + t * Rc := by
      generalize sizeC C = P
      lib_nat
    rw [e]
    exact Nat.add_le_add_right h1 _
end

end Found.Pnp2723

#print axioms Found.Pnp2723.cstC_size
#print axioms Found.Pnp2723.copy_size
#print axioms Found.Pnp2723.uy_gates
#print axioms Found.Pnp2723.sel_gates
#print axioms Found.Pnp2723.allC_len
#print axioms Found.Pnp2723.seq_size
#print axioms Found.Pnp2723.cand_size
#print axioms Found.Pnp2723.all_size
#print axioms Found.Pnp2723.round_size
#print axioms Found.Pnp2723.iter_size
