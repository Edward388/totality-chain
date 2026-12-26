/-
  T330 piece 2739. found/Pnp2739 -- H67 path (i), piece K6f-20d2: a candidate's point record.
  A candidate y is a constant: its point wires are the constant gates cstC y and its value wire is one more gate,
  the input variable x (base + idx y) (vgC), which is f y when the input holds the table of f. ptC appends both to C
  (eval_ptC, len_ptC); the new point record (rngC |C| y, |C| + |y|) reads y on its point wires and f y on its value
  wire, the records already on C keep their readings and their values, and all their wires lie inside (ptsV).
    * vgC, ptC, rdW_at0, rdW_at, eval_ptC, len_ptC, ptsV.
  CIC dependence: none.
-/
import found.Pnp2738
namespace Found.Pnp2739
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2512 (mapL)
open Found.Pnp2699 (ptF)
open Found.Pnp2711 (cstC rngC)
open Found.Pnp2712 (readW)

/-- The value gate of a constant candidate: the input variable at its table position. -/
def vgC (base : Nat) (y : List Bool) : Circ := [FmV.var (.inl (base + Found.Pnp2694.idx y))]

def ptC (base : Nat) (C : Circ) (y : List Bool) : Circ := (C ++ cstC y) ++ vgC base y

theorem rdW_at0 (b : Bool) (rest : List Bool) : forall u : List Bool, rdW (u ++ (b :: rest)) u.length = b
  | [] => rfl
  | _ :: u => rdW_at0 b rest u

theorem rdW_at (b : Bool) (u rest : List Bool) : forall vs : List Bool, rdW (vs ++ (u ++ (b :: rest))) (vs.length + u.length) = b
  | [] => by
    show rdW (u ++ (b :: rest)) (0 + u.length) = b
    rw [Nat.zero_add]
    exact rdW_at0 b rest u
  | _ :: vs => by
    show rdW (_ :: (vs ++ (u ++ (b :: rest)))) (vs.length + 1 + u.length) = b
    rw [Nat.succ_add]
    exact rdW_at b u rest vs

theorem eval_ptC (x : Nat -> Bool) (base : Nat) (C : Circ) (y : List Bool) :
    evalC x (ptC base C y) = evalC x C ++ (y ++ [x (base + Found.Pnp2694.idx y)]) := by
  unfold ptC
  rw [Found.Pnp679.evalC_app, Found.Pnp2711.eval_cst, <- Found.Owf140.app_assoc']
  rfl

theorem len_ptC (base : Nat) (C : Circ) (y : List Bool) : (ptC base C y).length = C.length + y.length + 1 := by
  unfold ptC vgC
  rw [Found.Pnp2621.len_app', Found.Pnp2621.len_app', Found.Pnp2712.len_cstC]
  rfl

/-- **The records after a candidate's point record.** -/
theorem ptsV (x : Nat -> Bool) (f : List Bool -> Bool) (k base : Nat)
    (hx : forall z : List Bool, z.length = k -> x (base + Found.Pnp2694.idx z) = f z)
    (C : Circ) (W0 : List (Prod (List Nat) Nat)) (ps : List (List Bool)) (y : List Bool) (hy : y.length = k)
    (hP : W0.map (fun p => readW x (evalC x C) p.1) = ps)
    (hWK : forall p, List.Mem p W0 -> (forall w, List.Mem w p.1 -> w < C.length) /\ p.2 < C.length)
    (hv : forall p, List.Mem p W0 -> rdV x (evalC x C) (.inr p.2) = f (readW x (evalC x C) p.1)) :
    (W0 ++ [(rngC C.length y, C.length + y.length)]).map (fun p => readW x (evalC x (ptC base C y)) p.1) = ps ++ [y] /\
    (forall p, List.Mem p (W0 ++ [(rngC C.length y, C.length + y.length)]) ->
      rdV x (evalC x (ptC base C y)) (.inr p.2) = f (readW x (evalC x (ptC base C y)) p.1)) /\
    (forall p, List.Mem p (W0 ++ [(rngC C.length y, C.length + y.length)]) ->
      (forall w, List.Mem w p.1 -> w < (ptC base C y).length) /\ p.2 < (ptC base C y).length) := by
  have hl : (evalC x C).length = C.length := Found.Pnp2697.len_evalC x C
  have hE := eval_ptC x base C y
  have hLen := len_ptC base C y
  have hold : forall p, List.Mem p W0 -> readW x (evalC x (ptC base C y)) p.1 = readW x (evalC x C) p.1 := by
    intro p hp
    rw [hE]
    exact Found.Pnp2712.read_ext x (evalC x C) _ p.1 (fun w hw => by rw [hl]; exact (hWK p hp).1 w hw)
  have hnew : readW x (evalC x (ptC base C y)) (rngC C.length y) = y := by
    rw [hE, <- hl]
    exact Found.Pnp2711.read_rng x y (evalC x C) [x (base + Found.Pnp2694.idx y)]
  have hvold : forall p, List.Mem p W0 -> rdV x (evalC x (ptC base C y)) (.inr p.2) = rdV x (evalC x C) (.inr p.2) := by
    intro p hp
    show rdW (evalC x (ptC base C y)) p.2 = rdW (evalC x C) p.2
    rw [hE]
    exact Found.Pnp679.nthW_app _ _ _ (by rw [hl]; exact (hWK p hp).2)
  have hvnew : rdV x (evalC x (ptC base C y)) (.inr (C.length + y.length)) = x (base + Found.Pnp2694.idx y) := by
    show rdW (evalC x (ptC base C y)) (C.length + y.length) = _
    rw [hE, <- hl]
    exact rdW_at _ y [] (evalC x C)
  refine ⟨?_, ?_, ?_⟩
  · rw [Found.Pnp2712.map_app', <- hP, Found.Pnp2712.map_ext_mem _ _ W0 hold]
    show _ ++ [readW x (evalC x (ptC base C y)) (rngC C.length y)] = _
    rw [hnew]
  · intro p hp
    cases Found.Pnp2691.mem_app_inv _ _ _ hp with
    | inl h => rw [hvold p h, hold p h]; exact hv p h
    | inr h =>
      cases h with
      | head => show rdV x _ (.inr (C.length + y.length)) = f (readW x _ (rngC C.length y)); rw [hvnew, hnew]; exact hx y hy
      | tail _ h' => exact nomatch h'
  · intro p hp
    rw [hLen]
    cases Found.Pnp2691.mem_app_inv _ _ _ hp with
    | inl h =>
      exact ⟨fun w hw => Nat.lt_of_lt_of_le ((hWK p h).1 w hw) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)),
        Nat.lt_of_lt_of_le (hWK p h).2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))⟩
    | inr h =>
      cases h with
      | head => exact ⟨fun w hw => Nat.lt_succ_of_lt (Found.Pnp2711.rng_lt _ _ w hw), Nat.lt_succ_self _⟩
      | tail _ h' => exact nomatch h'

end Found.Pnp2739

#print axioms Found.Pnp2739.rdW_at0
#print axioms Found.Pnp2739.rdW_at
#print axioms Found.Pnp2739.eval_ptC
#print axioms Found.Pnp2739.len_ptC
#print axioms Found.Pnp2739.ptsV
