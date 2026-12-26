/-
  T330 piece 2740. found/Pnp2740 -- H67 path (i), piece K6f-20d3: all candidates' counts, value wires.
  Each candidate y gets its point record by Pnp2739.ptC (constant point wires and one input-variable value gate)
  and then the value-wire candidate circuit of Pnp2738 (candOf, baseOf, allC). If the records already on the
  circuit carry their table values and the input holds the table of f, every candidate's count wires give its count
  in unary (all_valV, the value-wire form of Pnp2729.all_valL).
    * candOf, baseOf, allC, all_valV.
  CIC dependence: none.
-/
import found.Pnp2739
namespace Found.Pnp2740
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2696 (V)
open Found.Pnp2702 (rowsF)
open Found.Pnp2711 (cstC rngC)
open Found.Pnp2716 (cntV)
open Found.Pnp2512 (mapL)
open Found.Pnp2699 (ptF)
open Found.Pnp2737 (seqC)
open Found.Pnp2738 (candC)
open Found.Pnp2717 (len_rowsF)

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat)
  (W0 : List (Prod (List Nat) Nat)) (ps : List (List Bool)) (g : Nat -> List (List Bool)) (hh M : Nat)

def candOf (C : Circ) (y : List Bool) : Circ :=
  candC n L l f Cf (W0 ++ [(rngC C.length y, C.length + y.length)]) ps y g hh (Found.Pnp2739.ptC base C y) M

def baseOf (C : Circ) (y : List Bool) : Nat :=
  (seqC n L l f Cf (W0 ++ [(rngC C.length y, C.length + y.length)]) ps y g hh (Found.Pnp2739.ptC base C y) M).length + M * (M + 1)

/-- The count circuits of all candidates, with each candidate's count base. -/
def allC : List (List Bool) -> Circ -> Prod Circ (List (Prod Nat (List Bool)))
  | [], C => (C, [])
  | y :: ys, C => ((allC ys (candOf n L l f Cf base W0 ps g hh M C y)).1,
      (baseOf n L l f Cf base W0 ps g hh M C y, y) :: (allC ys (candOf n L l f Cf base W0 ps g hh M C y)).2)

/-- **All candidates' counts on unary wires, value wires.** -/
theorem all_valV (hC : forall (y : List Bool), y.length = k -> forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y))
    (x : Nat -> Bool) (C0 : Circ)
    (hWK : forall p, List.Mem p W0 -> (forall w, List.Mem w p.1 -> w < C0.length) /\ p.2 < C0.length)
    (hv : forall p, List.Mem p W0 -> rdV x (evalC x C0) (.inr p.2) = f (Found.Pnp2712.readW x (evalC x C0) p.1))
    (hx : forall z : List Bool, z.length = k -> x (base + Found.Pnp2694.idx z) = f z)
    (hP : W0.map (fun p => Found.Pnp2712.readW x (evalC x C0) p.1) = ps)
    (ho : forall (y : List Bool), y.length = k -> forall m, m < M -> (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) :
    forall (ys : List (List Bool)) (C : Circ), (Exists fun rest => evalC x C = evalC x C0 ++ rest) ->
      (forall y, List.Mem y ys -> y.length = k) ->
      (Exists fun rest => evalC x (allC n L l f Cf base W0 ps g hh M ys C).1 = evalC x C ++ rest) /\
      (allC n L l f Cf base W0 ps g hh M ys C).2.map Prod.snd = ys /\
      (forall p, List.Mem p (allC n L l f Cf base W0 ps g hh M ys C).2 -> forall j, j < M + 1 ->
        p.1 + j < (evalC x (allC n L l f Cf base W0 ps g hh M ys C).1).length /\
        rdW (evalC x (allC n L l f Cf base W0 ps g hh M ys C).1) (p.1 + j) = Nat.ble j (cntV n L l M hh f g ps p.2))
  | [], C, _, _ => ⟨⟨[], (Found.Owf125.app_nil' _).symm⟩, rfl, fun _ h => nomatch h⟩
  | y :: ys, C, ⟨r0, hr0⟩, hyk => by
    have hl0 : (evalC x C0).length = C0.length := Found.Pnp2697.len_evalC x C0
    have hlC : C0.length ≤ C.length := by
      rw [<- hl0, <- Found.Pnp2697.len_evalC x C, hr0, Found.Pnp2621.len_app']; exact Nat.le_add_right _ _
    have hWC : forall p, List.Mem p W0 -> (forall w, List.Mem w p.1 -> w < C.length) /\ p.2 < C.length :=
      fun p hp => ⟨fun w hw => Nat.lt_of_lt_of_le ((hWK p hp).1 w hw) hlC, Nat.lt_of_lt_of_le (hWK p hp).2 hlC⟩
    have hrd : forall p, List.Mem p W0 -> Found.Pnp2712.readW x (evalC x C) p.1 = Found.Pnp2712.readW x (evalC x C0) p.1 := by
      intro p hp
      rw [hr0]
      exact Found.Pnp2712.read_ext x (evalC x C0) r0 p.1 (fun w hw => by rw [hl0]; exact (hWK p hp).1 w hw)
    have hPC : W0.map (fun p => Found.Pnp2712.readW x (evalC x C) p.1) = ps := by
      rw [<- hP]
      exact Found.Pnp2712.map_ext_mem _ _ W0 hrd
    have hvC : forall p, List.Mem p W0 -> rdV x (evalC x C) (.inr p.2) = f (Found.Pnp2712.readW x (evalC x C) p.1) := by
      intro p hp
      rw [hrd p hp, <- hv p hp]
      show rdW (evalC x C) p.2 = rdW (evalC x C0) p.2
      rw [hr0]
      exact Found.Pnp679.nthW_app _ _ _ (by rw [hl0]; exact (hWK p hp).2)
    obtain ⟨hPy, hvy, hWy⟩ := Found.Pnp2739.ptsV x f k base hx C W0 ps y (hyk y (.head _)) hPC hWC hvC
    have hcore := Found.Pnp2738.cand_coreV n L l f Cf (W0 ++ [(rngC C.length y, C.length + y.length)]) ps y g hh
      (Found.Pnp2739.ptC base C y) M (hC y (hyk y (.head _))) x hWy hvy hPy (ho y (hyk y (.head _))) hT
    obtain ⟨⟨r1, hr1⟩, hcv⟩ := hcore
    have hD : candOf n L l f Cf base W0 ps g hh M C y =
        candC n L l f Cf (W0 ++ [(rngC C.length y, C.length + y.length)]) ps y g hh (Found.Pnp2739.ptC base C y) M := rfl
    have hpreD : Exists fun rest => evalC x (candOf n L l f Cf base W0 ps g hh M C y) = evalC x C ++ rest := by
      refine ⟨(y ++ [x (base + Found.Pnp2694.idx y)]) ++ r1, ?_⟩
      rw [hD, hr1, Found.Pnp2739.eval_ptC, Found.Owf140.app_assoc']
    obtain ⟨r2, hr2⟩ := hpreD
    have ih := all_valV hC x C0 hWK hv hx hP ho hT ys (candOf n L l f Cf base W0 ps g hh M C y)
      ⟨r0 ++ r2, by rw [hr2, hr0, Found.Owf140.app_assoc']⟩ (fun y' hy' => hyk y' (.tail _ hy'))
    obtain ⟨⟨r3, hr3⟩, hmap, hall⟩ := ih
    generalize hF : allC n L l f Cf base W0 ps g hh M ys (candOf n L l f Cf base W0 ps g hh M C y) = F at hr3 hmap hall
    have hF1 : allC n L l f Cf base W0 ps g hh M (y :: ys) C = (F.1, (baseOf n L l f Cf base W0 ps g hh M C y, y) :: F.2) := by
      rw [<- hF]; rfl
    rw [hF1]
    refine ⟨⟨r2 ++ r3, by rw [hr3, hr2, Found.Owf140.app_assoc']⟩, congrArg (y :: ·) hmap, ?_⟩
    intro p hp j hj
    cases hp with
    | tail _ hp' => exact hall p hp' j hj
    | head =>
      generalize hS : (seqC n L l f Cf (W0 ++ [(rngC C.length y, C.length + y.length)]) ps y g hh (Found.Pnp2739.ptC base C y) M).length = sl at hcv
      have hb : baseOf n L l f Cf base W0 ps g hh M C y = sl + M * (M + 1) := by
        unfold baseOf; rw [hS]
      have hlenD : (evalC x (candOf n L l f Cf base W0 ps g hh M C y)).length = sl + (M + 1) * (M + 1) := by
        rw [Found.Pnp2697.len_evalC, hD]
        unfold candC
        rw [Found.Pnp2621.len_app', len_rowsF, hS]
      have hlt : sl + M * (M + 1) + j < (evalC x (candOf n L l f Cf base W0 ps g hh M C y)).length := by
        rw [hlenD]
        have e : sl + (M + 1) * (M + 1) = sl + M * (M + 1) + (M + 1) := by
          generalize sl = A
          lib_nat
        rw [e]
        exact Nat.add_lt_add_left hj _
      show baseOf n L l f Cf base W0 ps g hh M C y + j < _ /\ rdW _ (baseOf n L l f Cf base W0 ps g hh M C y + j) = _
      rw [hb, hr3]
      refine ⟨Nat.lt_of_lt_of_le hlt (by rw [Found.Pnp2621.len_app']; exact Nat.le_add_right _ _), ?_⟩
      rw [Found.Pnp679.nthW_app _ _ _ hlt, hD]
      exact hcv j hj
end

end Found.Pnp2740

#print axioms Found.Pnp2740.all_valV
