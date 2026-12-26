/-
  T330 piece 2747. found/Pnp2747 -- H67 path (i), piece K6f-20g2: the size of the value-wire candidates.
  The size count of Pnp2733 (seq_sizeB, cand_sizeB, all_sizeB) redone for the value-wire circuits of Pnp2737,
  Pnp2738 and Pnp2740, with the value-wire gadget bound G asked only at m < M. A candidate's point record costs its
  |y| constant gates and one value gate (ptC_size), so each candidate adds at most
  n + 2 + (M G + (M + 1) 3 (M + 1)) (all_sizeV).
    * seq_sizeV, cand_sizeV, ptC_size, allC_lenV, all_sizeV.
  CIC dependence: none.
-/
import found.Pnp2745
namespace Found.Pnp2747
set_option autoImplicit false
open Found.Pnp314 (FmV gatesV)
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2696 (V)
open Found.Pnp2711 (cstC rngC)
open Found.Pnp2726 (len_app1)

theorem ptC_size (base : Nat) (C : Circ) (y : List Bool) :
    sizeC (Found.Pnp2739.ptC base C y) = sizeC C + y.length + 1 := by
  unfold Found.Pnp2739.ptC Found.Pnp2739.vgC
  rw [Found.Pnp2693.size_app, Found.Pnp2693.size_app, Found.Pnp2723.cstC_size]
  rfl

theorem allC_lenV (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
    (W0 : List (Prod (List Nat) Nat)) (ps : List (List Bool)) (g : Nat -> List (List Bool)) (hh M : Nat) :
    forall (ys : List (List Bool)) (C : Circ), (Found.Pnp2740.allC n L l f Cf base W0 ps g hh M ys C).2.length = ys.length
  | [], _ => rfl
  | _ :: ys, _ => congrArg (· + 1) (allC_lenV n L l f Cf base W0 ps g hh M ys _)

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
  (g : Nat -> List (List Bool)) (hh M G Wb : Nat)
  (hG : forall (W : List (Prod (List Nat) Nat)) (ps : List (List Bool)) (y : List Bool) (m : Nat) (C1 : Circ),
    (forall p, List.Mem p W -> p.1.length = n + 1) -> W.length ≤ Wb -> m < M ->
    sizeC (Found.Pnp2737.thrC n L l f Cf W ps y g hh m C1) ≤ sizeC C1 + G)
include hG

theorem seq_sizeV (W : List (Prod (List Nat) Nat)) (hW : forall p, List.Mem p W -> p.1.length = n + 1) (hWb : W.length ≤ Wb)
    (ps : List (List Bool)) (y : List Bool) (G0 : Circ) :
    forall m, m ≤ M -> sizeC (Found.Pnp2737.seqC n L l f Cf W ps y g hh G0 m) ≤ sizeC G0 + m * G
  | 0, _ => Nat.le_add_right _ _
  | m + 1, hm => by
    show sizeC (Found.Pnp2737.thrC n L l f Cf W ps y g hh m (Found.Pnp2737.seqC n L l f Cf W ps y g hh G0 m)) ≤ _
    have e : sizeC G0 + (m + 1) * G = sizeC G0 + m * G + G := by lib_nat
    rw [e]
    exact Nat.le_trans (hG W ps y m _ hW hWb hm) (Nat.add_le_add_right (seq_sizeV W hW hWb ps y G0 m (Nat.le_of_succ_le hm)) G)

theorem cand_sizeV (W : List (Prod (List Nat) Nat)) (hW : forall p, List.Mem p W -> p.1.length = n + 1) (hWb : W.length ≤ Wb)
    (ps : List (List Bool)) (y : List Bool) (G0 : Circ) :
    sizeC (Found.Pnp2738.candC n L l f Cf W ps y g hh G0 M) ≤ sizeC G0 + (M * G + (M + 1) * (3 * (M + 1))) := by
  unfold Found.Pnp2738.candC
  rw [Found.Pnp2693.size_app, <- Nat.add_assoc]
  apply Nat.add_le_add (seq_sizeV n L l f Cf g hh M G Wb hG W hW hWb ps y G0 M (Nat.le_refl M))
  apply Found.Pnp2702.size_rows
  intro i
  unfold Found.Pnp2738.ansW
  cases Nat.blt i M <;> rfl

theorem all_sizeV (W0 : List (Prod (List Nat) Nat)) (hW0 : forall p, List.Mem p W0 -> p.1.length = n + 1) (hWb : W0.length + 1 ≤ Wb)
    (ps : List (List Bool)) :
    forall (ys : List (List Bool)) (C : Circ), (forall y, List.Mem y ys -> y.length = n + 1) ->
      sizeC (Found.Pnp2740.allC n L l f Cf base W0 ps g hh M ys C).1 ≤
        sizeC C + ys.length * (n + 2 + (M * G + (M + 1) * (3 * (M + 1))))
  | [], _, _ => Nat.le_add_right _ _
  | y :: ys, C, hy => by
    show sizeC (Found.Pnp2740.allC n L l f Cf base W0 ps g hh M ys
      (Found.Pnp2740.candOf n L l f Cf base W0 ps g hh M C y)).1 ≤ _
    have h1 := all_sizeV W0 hW0 hWb ps ys (Found.Pnp2740.candOf n L l f Cf base W0 ps g hh M C y)
      (fun y' h => hy y' (.tail _ h))
    have hWn : forall p, List.Mem p (W0 ++ [(rngC C.length y, C.length + y.length)]) -> p.1.length = n + 1 := by
      intro p hp
      cases Found.Pnp2691.mem_app_inv _ _ _ hp with
      | inl h => exact hW0 p h
      | inr h =>
        cases h with
        | head => exact (Found.Pnp2711.len_rngC _ _).trans (hy y (.head _))
        | tail _ h' => exact nomatch h'
    have h2 : sizeC (Found.Pnp2740.candOf n L l f Cf base W0 ps g hh M C y) ≤
        sizeC C + (n + 2 + (M * G + (M + 1) * (3 * (M + 1)))) := by
      have := cand_sizeV n L l f Cf g hh M G Wb hG (W0 ++ [(rngC C.length y, C.length + y.length)])
        hWn (by rw [len_app1]; exact hWb) ps y (Found.Pnp2739.ptC base C y)
      rw [ptC_size] at this
      refine Nat.le_trans this (Nat.le_of_eq ?_)
      rw [hy y (.head _)]
      generalize sizeC C = P
      generalize M * G + (M + 1) * (3 * (M + 1)) = Q
      lib_nat
    refine Nat.le_trans h1 ?_
    have e : sizeC C + (ys.length + 1) * (n + 2 + (M * G + (M + 1) * (3 * (M + 1)))) =
        sizeC C + (n + 2 + (M * G + (M + 1) * (3 * (M + 1)))) + ys.length * (n + 2 + (M * G + (M + 1) * (3 * (M + 1)))) := by
      generalize n + 2 + (M * G + (M + 1) * (3 * (M + 1))) = Z
      generalize sizeC C = P
      lib_nat
    show _ ≤ sizeC C + (ys.length + 1) * _
    rw [e]
    exact Nat.add_le_add_right h2 _
end

end Found.Pnp2747

#print axioms Found.Pnp2747.ptC_size
#print axioms Found.Pnp2747.allC_lenV
#print axioms Found.Pnp2747.seq_sizeV
#print axioms Found.Pnp2747.cand_sizeV
#print axioms Found.Pnp2747.all_sizeV
