/-
  T330 piece 2717. found/Pnp2717 -- H67 path (i), piece K6f-15e2: the counts of all candidates, one after another.
  allC ys C appends, for each candidate y of ys in turn, the constant wires of y and its count circuit
  (Pnp2714.candC, with point wires W0 ++ [rngC |C| y], Pnp2712) and records the pair (base, y), base being the start of
  y's unary count wires. If the earlier points ps are on wires W0 of the start circuit C0, then after allC every
  recorded pair (b, y) has wires b + j, j <= M, inside the circuit saying Nat.ble j (cntV ps y) (all_val; cntV of
  Pnp2716), the recorded points are ys in order, and the start values stay a prefix.
    * len_rowsF, candOf, baseOf, allC, all_val.
  CIC dependence: none.
-/
import found.Pnp2716
namespace Found.Pnp2717
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2696 (V)
open Found.Pnp2702 (rowsF)
open Found.Pnp2711 (cstC rngC)
open Found.Pnp2713 (seqC)
open Found.Pnp2714 (candC)
open Found.Pnp2716 (cntV)

theorem len_rowsF (K S : Nat) (ans : Nat -> V) : forall M, (rowsF K S ans M).length = (M + 1) * S
  | 0 => by
    show (Found.Pnp2702.row0 S).length = (0 + 1) * S
    unfold Found.Pnp2702.row0
    rw [Found.Pnp2702.len_mapL_upto]
    lib_nat
  | M + 1 => by
    show (rowsF K S ans M ++ Found.Pnp2702.rowF K S M ans).length = (M + 1 + 1) * S
    rw [Found.Pnp2621.len_app', len_rowsF K S ans M]
    unfold Found.Pnp2702.rowF
    rw [Found.Pnp2702.len_mapL_upto]
    lib_nat

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat) (W0 : List (List Nat))
  (ps : List (List Bool)) (g : Nat -> List (List Bool)) (hh M : Nat)

def candOf (C : Circ) (y : List Bool) : Circ :=
  candC n L l f Cf k base (W0 ++ [rngC C.length y]) ps y g hh (C ++ cstC y) M

def baseOf (C : Circ) (y : List Bool) : Nat :=
  (seqC n L l f Cf k base (W0 ++ [rngC C.length y]) ps y g hh (C ++ cstC y) M).length + M * (M + 1)

/-- The count circuits of all candidates, with each candidate's count base. -/
def allC : List (List Bool) -> Circ -> Prod Circ (List (Prod Nat (List Bool)))
  | [], C => (C, [])
  | y :: ys, C => ((allC ys (candOf n L l f Cf k base W0 ps g hh M C y)).1,
      (baseOf n L l f Cf k base W0 ps g hh M C y, y) :: (allC ys (candOf n L l f Cf k base W0 ps g hh M C y)).2)

/-- **All candidates' counts on unary wires.** -/
theorem all_val (hC : Found.Pnp2679.CSpec n L l f Cf) (x : Nat -> Bool) (C0 : Circ)
    (hWk : forall ws, List.Mem ws W0 -> ws.length = k)
    (hWK : forall ws, List.Mem ws W0 -> forall w, List.Mem w ws -> w < C0.length)
    (hx : forall z : List Bool, z.length = k -> x (base + Found.Pnp2694.idx z) = f z)
    (hP : W0.map (Found.Pnp2712.readW x (evalC x C0)) = ps)
    (ho : forall (y : List Bool) m, (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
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
    have hcore := Found.Pnp2714.cand_core n L l f Cf k base (W0 ++ [rngC C.length y]) ps y g hh (C ++ cstC y) M hC x
      (Found.Pnp2712.pts_len C W0 y k hWk (hyk y (.head _))) (Found.Pnp2712.pts_lt C W0 y hWC) hx hPy (ho y) hT
    obtain ⟨⟨r1, hr1⟩, hv⟩ := hcore
    have hD : candOf n L l f Cf k base W0 ps g hh M C y =
        candC n L l f Cf k base (W0 ++ [rngC C.length y]) ps y g hh (C ++ cstC y) M := rfl
    have hpreD : Exists fun rest => evalC x (candOf n L l f Cf k base W0 ps g hh M C y) = evalC x C ++ rest := by
      refine ⟨y ++ r1, ?_⟩
      rw [hD, hr1, Found.Pnp2711.eval_cst, Found.Owf140.app_assoc']
    obtain ⟨r2, hr2⟩ := hpreD
    have ih := all_val hC x C0 hWk hWK hx hP ho hT ys (candOf n L l f Cf k base W0 ps g hh M C y)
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

end Found.Pnp2717

#print axioms Found.Pnp2717.len_rowsF
#print axioms Found.Pnp2717.all_val
