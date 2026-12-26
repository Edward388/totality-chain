/-
  T330 piece 2816. found/Pnp2816 -- H67 path (i), piece K6f-23c: the round circuit does not depend on the table.
  The round circuits of the live chain (chR ... iterC, Pnp2737-2743) take the table f as an argument, but they only
  use it through the length of the counter question, (Qof f q).length. That length is the same for every table
  (qof_len): the question lists the points with one bit each, and the encoding length does not see the bit. Carrying
  this through every definition (chR_f ... iterC_f) shows that the round circuit for f is literally the round circuit
  for any other table f'. So one circuit per input length serves every table, as P/poly needs. No function
  extensionality is used: the function arguments (answer formulas, rows) are handled by pointwise congruence lemmas
  (mapL_congr, rowsF_congr).
    * pchain_len, qof_len, mapL_congr, cellF_congr, rowsF_congr, chR_f, thrC_f, thrO_f, seqC_f, outW_f, ansW_f, candC_f,
      candOf_f, baseOf_f, allC_f, roundC_f, roundB_f, roundP_f, iterC_f.
  CIC dependence: none.
-/
import found.Pnp2815
namespace Found.Pnp2816
set_option autoImplicit false
open Found.Pnp679 (Circ)
open Found.Pnp2696 (V)
open Found.Pnp314 (FmV)

theorem pchain_len (f f' : List Bool -> Bool) : forall ys : List (List Bool),
    (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f ys)).length = (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f' ys)).length
  | [] => rfl
  | y :: ys => by
    show (Found.Pnp4.enc (Found.Pnp4.enc y [f y]) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f ys))).length =
      (Found.Pnp4.enc (Found.Pnp4.enc y [f' y]) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f' ys))).length
    rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, pchain_len f f' ys]
    rfl

/-- **The counter question has the same length for every table.** -/
theorem qof_len (f f' : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) :
    (Found.Pnp2679.Qof f q).length = (Found.Pnp2679.Qof f' q).length := by
  show (Found.Pnp4.enc (Found.Pnp23.tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length)
      (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])))).length =
    (Found.Pnp4.enc (Found.Pnp23.tr (Found.Pnp2673.pairsOf f' (q.1 ++ [q.2])).length)
      (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f' (q.1 ++ [q.2])))).length
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len, Found.Owf147.tr_len, pchain_len f f']
  show (List.map _ (q.1 ++ [q.2])).length + (List.map _ (q.1 ++ [q.2])).length + 2 + _ =
    (List.map _ (q.1 ++ [q.2])).length + (List.map _ (q.1 ++ [q.2])).length + 2 + _
  rw [Found.Pnp2665.len_map', Found.Pnp2665.len_map']

theorem mapL_congr {A B : Type} (F F' : A -> B) : forall l : List A, (forall a, List.Mem a l -> F a = F' a) ->
    Found.Pnp2512.mapL F l = Found.Pnp2512.mapL F' l
  | [], _ => rfl
  | a :: l, h => by
    show F a :: Found.Pnp2512.mapL F l = F' a :: Found.Pnp2512.mapL F' l
    rw [h a (.head _), mapL_congr F F' l (fun b hb => h b (.tail _ hb))]

theorem cellF_congr (K S i : Nat) (ans ans' : Nat -> V) (h : ans i = ans' i) (j : Nat) :
    Found.Pnp2702.cellF K S i ans j = Found.Pnp2702.cellF K S i ans' j := by
  cases j with
  | zero => rfl
  | succ j =>
    show FmV.or (FmV.and (ans i) _) _ = FmV.or (FmV.and (ans' i) _) _
    rw [h]

theorem rowsF_congr (K S : Nat) (ans ans' : Nat -> V) (h : forall i, ans i = ans' i) : forall M,
    Found.Pnp2702.rowsF K S ans M = Found.Pnp2702.rowsF K S ans' M
  | 0 => rfl
  | M + 1 => by
    show Found.Pnp2702.rowsF K S ans M ++ Found.Pnp2512.mapL (Found.Pnp2702.cellF K S M ans) (Found.Pnp2702.upto S) =
      Found.Pnp2702.rowsF K S ans' M ++ Found.Pnp2512.mapL (Found.Pnp2702.cellF K S M ans') (Found.Pnp2702.upto S)
    rw [rowsF_congr K S ans ans' h M, mapL_congr _ _ _ (fun j _ => cellF_congr K S M ans ans' (h M) j)]

section
variable (n L l : Nat) (f f' : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (W : List (Prod (List Nat) Nat))
  (ps : List (List Bool)) (y : List Bool) (g : Nat -> List (List Bool)) (hh : Nat) (G0 : Circ) (M : Nat)

theorem chR_f (m : Nat) (C1 : Circ) : Found.Pnp2737.chR n L l f Cf W ps y g m C1 = Found.Pnp2737.chR n L l f' Cf W ps y g m C1 := by
  unfold Found.Pnp2737.chR
  rw [qof_len f f' (ps, y)]

theorem thrC_f (m : Nat) (C1 : Circ) : Found.Pnp2737.thrC n L l f Cf W ps y g hh m C1 = Found.Pnp2737.thrC n L l f' Cf W ps y g hh m C1 := by
  unfold Found.Pnp2737.thrC
  rw [chR_f n L l f f' Cf W ps y g m C1]

theorem thrO_f (m : Nat) (C1 : Circ) : Found.Pnp2737.thrO n L l f Cf W ps y g hh m C1 = Found.Pnp2737.thrO n L l f' Cf W ps y g hh m C1 := by
  unfold Found.Pnp2737.thrO
  rw [chR_f n L l f f' Cf W ps y g m C1]

theorem seqC_f : forall m, Found.Pnp2737.seqC n L l f Cf W ps y g hh G0 m = Found.Pnp2737.seqC n L l f' Cf W ps y g hh G0 m
  | 0 => rfl
  | m + 1 => by
    show Found.Pnp2737.thrC n L l f Cf W ps y g hh m (Found.Pnp2737.seqC n L l f Cf W ps y g hh G0 m) =
      Found.Pnp2737.thrC n L l f' Cf W ps y g hh m (Found.Pnp2737.seqC n L l f' Cf W ps y g hh G0 m)
    rw [seqC_f m, thrC_f]

theorem outW_f (j : Nat) : Found.Pnp2737.outW n L l f Cf W ps y g hh G0 j = Found.Pnp2737.outW n L l f' Cf W ps y g hh G0 j := by
  unfold Found.Pnp2737.outW
  rw [seqC_f n L l f f' Cf W ps y g hh G0 j, thrO_f]

theorem ansW_f (i : Nat) : Found.Pnp2738.ansW n L l f Cf W ps y g hh G0 M i = Found.Pnp2738.ansW n L l f' Cf W ps y g hh G0 M i := by
  unfold Found.Pnp2738.ansW
  rw [outW_f n L l f f' Cf W ps y g hh G0 i]

theorem candC_f : Found.Pnp2738.candC n L l f Cf W ps y g hh G0 M = Found.Pnp2738.candC n L l f' Cf W ps y g hh G0 M := by
  unfold Found.Pnp2738.candC
  rw [seqC_f n L l f f' Cf W ps y g hh G0 M,
    rowsF_congr _ _ _ _ (fun i => ansW_f n L l f f' Cf W ps y g hh G0 M i) M]
end

section
variable (n L l : Nat) (f f' : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
  (W0 : List (Prod (List Nat) Nat)) (ps : List (List Bool)) (g : Nat -> List (List Bool)) (hh M : Nat)

theorem candOf_f (C : Circ) (y : List Bool) :
    Found.Pnp2740.candOf n L l f Cf base W0 ps g hh M C y = Found.Pnp2740.candOf n L l f' Cf base W0 ps g hh M C y := by
  unfold Found.Pnp2740.candOf
  rw [candC_f]

theorem baseOf_f (C : Circ) (y : List Bool) :
    Found.Pnp2740.baseOf n L l f Cf base W0 ps g hh M C y = Found.Pnp2740.baseOf n L l f' Cf base W0 ps g hh M C y := by
  unfold Found.Pnp2740.baseOf
  rw [seqC_f]

theorem allC_f : forall (ys : List (List Bool)) (C : Circ),
    Found.Pnp2740.allC n L l f Cf base W0 ps g hh M ys C = Found.Pnp2740.allC n L l f' Cf base W0 ps g hh M ys C
  | [], _ => rfl
  | y :: ys, C => by
    show ((Found.Pnp2740.allC n L l f Cf base W0 ps g hh M ys (Found.Pnp2740.candOf n L l f Cf base W0 ps g hh M C y)).1,
        (Found.Pnp2740.baseOf n L l f Cf base W0 ps g hh M C y, y) ::
          (Found.Pnp2740.allC n L l f Cf base W0 ps g hh M ys (Found.Pnp2740.candOf n L l f Cf base W0 ps g hh M C y)).2) =
      ((Found.Pnp2740.allC n L l f' Cf base W0 ps g hh M ys (Found.Pnp2740.candOf n L l f' Cf base W0 ps g hh M C y)).1,
        (Found.Pnp2740.baseOf n L l f' Cf base W0 ps g hh M C y, y) ::
          (Found.Pnp2740.allC n L l f' Cf base W0 ps g hh M ys (Found.Pnp2740.candOf n L l f' Cf base W0 ps g hh M C y)).2)
    rw [candOf_f, baseOf_f, allC_f ys]
end

section
variable (n L l : Nat) (f f' : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat)
  (W0 : List (Prod (List Nat) Nat)) (ps : List (List Bool)) (g : Nat -> List (List Bool)) (hh M : Nat)

theorem roundC_f (C : Circ) (y1 : List Bool) (ys : List (List Bool)) :
    Found.Pnp2741.roundC n L l f Cf k base W0 ps g hh M C y1 ys = Found.Pnp2741.roundC n L l f' Cf k base W0 ps g hh M C y1 ys := by
  unfold Found.Pnp2741.roundC
  rw [allC_f n L l f f' Cf base W0 ps g hh M (y1 :: ys) C, baseOf_f, candOf_f, allC_f n L l f f' Cf base W0 ps g hh M ys]

theorem roundB_f (C : Circ) (y1 : List Bool) (ys : List (List Bool)) :
    Found.Pnp2741.roundB n L l f Cf k base W0 ps g hh M C y1 ys = Found.Pnp2741.roundB n L l f' Cf k base W0 ps g hh M C y1 ys := by
  unfold Found.Pnp2741.roundB
  rw [allC_f n L l f f' Cf base W0 ps g hh M (y1 :: ys) C, baseOf_f, candOf_f, allC_f n L l f f' Cf base W0 ps g hh M ys]
end

section
variable (n L l : Nat) (f f' : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
  (g : Nat -> List (List Bool)) (hh M : Nat) (y1 : List Bool) (ys : List (List Bool))

theorem roundP_f (C : Circ) (Ws : List (Prod (List Nat) Nat)) :
    Found.Pnp2743.roundP n L l f Cf base g hh M y1 ys C Ws = Found.Pnp2743.roundP n L l f' Cf base g hh M y1 ys C Ws := by
  unfold Found.Pnp2743.roundP
  rw [roundC_f, roundB_f]

/-- **The round circuit is the same for every table.** -/
theorem iterC_f : forall (t : Nat) (C : Circ) (Ws : List (Prod (List Nat) Nat)),
    Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t C Ws = Found.Pnp2743.iterC n L l f' Cf base g hh M y1 ys t C Ws
  | 0, _, _ => rfl
  | t + 1, C, Ws => by
    show Found.Pnp2743.iterC n L l f Cf base g hh M y1 ys t (Found.Pnp2743.roundP n L l f Cf base g hh M y1 ys C Ws) _ =
      Found.Pnp2743.iterC n L l f' Cf base g hh M y1 ys t (Found.Pnp2743.roundP n L l f' Cf base g hh M y1 ys C Ws) _
    rw [roundP_f n L l f f', roundC_f n L l f f', iterC_f t]
end

end Found.Pnp2816

#print axioms Found.Pnp2816.pchain_len
#print axioms Found.Pnp2816.qof_len
#print axioms Found.Pnp2816.mapL_congr
#print axioms Found.Pnp2816.cellF_congr
#print axioms Found.Pnp2816.rowsF_congr
#print axioms Found.Pnp2816.chR_f
#print axioms Found.Pnp2816.thrC_f
#print axioms Found.Pnp2816.thrO_f
#print axioms Found.Pnp2816.seqC_f
#print axioms Found.Pnp2816.outW_f
#print axioms Found.Pnp2816.ansW_f
#print axioms Found.Pnp2816.candC_f
#print axioms Found.Pnp2816.candOf_f
#print axioms Found.Pnp2816.baseOf_f
#print axioms Found.Pnp2816.allC_f
#print axioms Found.Pnp2816.roundC_f
#print axioms Found.Pnp2816.roundB_f
#print axioms Found.Pnp2816.roundP_f
#print axioms Found.Pnp2816.iterC_f
