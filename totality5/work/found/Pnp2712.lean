/-
  T330 piece 2712. found/Pnp2712 -- H67 path (i), piece K6f-15b: the point wires of a round's candidate.
  In a round the earlier points ps sit on wires W0 of the circuit C0 so far (all below C0.length), and the candidate
  y is put on constant wires after C0 (Pnp2711). The wire list W0 ++ [rngC C0.length y] then reads ps ++ [y] on
  C0 ++ cstC y (pts_wires), which is the hypothesis hP of the threshold gadget Pnp2705.thr_gad with C1 = C0 ++ cstC y;
  all its wires are below (C0 ++ cstC y).length (pts_lt), and every wire list has the point length when the
  earlier ones do (pts_len).
    * map_app', readW, pts_wires, pts_lt, pts_len.
  CIC dependence: none.
-/
import found.Pnp2711
namespace Found.Pnp2712
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V)
open Found.Pnp2699 (ptF)
open Found.Pnp2711 (cstC rngC)

theorem map_app' {A B : Type} (g : A -> B) : forall l m : List A, (l ++ m).map g = l.map g ++ m.map g
  | [], _ => rfl
  | a :: l, m => congrArg (g a :: ·) (map_app' g l m)

/-- Reading a wire list on values vs. -/
def readW (x : Nat -> Bool) (vs : List Bool) (ws : List Nat) : List Bool := mapL (evV (rdV x vs)) (ptF ws)

theorem read_ext (x : Nat -> Bool) (vs rest : List Bool) (ws : List Nat) (h : forall w, List.Mem w ws -> w < vs.length) :
    readW x (vs ++ rest) ws = readW x vs ws :=
  Found.Pnp2703.mapL_ev_ext x vs rest (ptF ws) (Found.Pnp2699.rb_ptF vs.length ws h)

theorem map_ext_mem {A B : Type} (g1 g2 : A -> B) : forall l : List A, (forall a, List.Mem a l -> g1 a = g2 a) -> l.map g1 = l.map g2
  | [], _ => rfl
  | a :: l, h => by
    show g1 a :: l.map g1 = g2 a :: l.map g2
    rw [h a (.head _), map_ext_mem g1 g2 l (fun b hb => h b (.tail _ hb))]

/-- **The point wires read ps ++ [y].** -/
theorem pts_wires (x : Nat -> Bool) (C0 : Circ) (W0 : List (List Nat)) (ps : List (List Bool)) (y : List Bool)
    (hW0 : W0.map (readW x (evalC x C0)) = ps) (hlt : forall ws, List.Mem ws W0 -> forall w, List.Mem w ws -> w < C0.length) :
    (W0 ++ [rngC C0.length y]).map (fun ws => mapL (evV (rdV x (evalC x (C0 ++ cstC y)))) (ptF ws)) = ps ++ [y] := by
  rw [map_app', Found.Pnp2711.eval_cst]
  have hl : (evalC x C0).length = C0.length := Found.Pnp2697.len_evalC x C0
  have h1 : W0.map (fun ws => mapL (evV (rdV x (evalC x C0 ++ y))) (ptF ws)) = ps := by
    rw [<- hW0]
    exact map_ext_mem _ _ W0 (fun ws hws => read_ext x (evalC x C0) y ws (fun w hw => by rw [hl]; exact hlt ws hws w hw))
  rw [h1]
  have h2 : mapL (evV (rdV x (evalC x C0 ++ y))) (ptF (rngC C0.length y)) = y := by
    have := Found.Pnp2711.read_rng x y (evalC x C0) []
    rw [Found.Owf125.app_nil', hl] at this
    exact this
  show ps ++ [mapL (evV (rdV x (evalC x C0 ++ y))) (ptF (rngC C0.length y))] = ps ++ [y]
  rw [h2]

theorem len_cstC : forall y : List Bool, (cstC y).length = y.length
  | [] => rfl
  | _ :: y => congrArg (· + 1) (len_cstC y)

theorem pts_lt (C0 : Circ) (W0 : List (List Nat)) (y : List Bool)
    (hlt : forall ws, List.Mem ws W0 -> forall w, List.Mem w ws -> w < C0.length) :
    forall ws, List.Mem ws (W0 ++ [rngC C0.length y]) -> forall w, List.Mem w ws -> w < (C0 ++ cstC y).length := by
  intro ws hws w hw
  rw [Found.Pnp2621.len_app', len_cstC]
  cases Found.Pnp2691.mem_app_inv _ _ _ hws with
  | inl h => exact Nat.lt_of_lt_of_le (hlt ws h w hw) (Nat.le_add_right _ _)
  | inr h =>
    cases h with
    | head => exact Found.Pnp2711.rng_lt C0.length y w hw
    | tail _ h' => exact nomatch h'

theorem pts_len (C0 : Circ) (W0 : List (List Nat)) (y : List Bool) (k : Nat) (hk : forall ws, List.Mem ws W0 -> ws.length = k)
    (hy : y.length = k) : forall ws, List.Mem ws (W0 ++ [rngC C0.length y]) -> ws.length = k := by
  intro ws hws
  cases Found.Pnp2691.mem_app_inv _ _ _ hws with
  | inl h => exact hk ws h
  | inr h =>
    cases h with
    | head => exact (Found.Pnp2711.len_rngC C0.length y).trans hy
    | tail _ h' => exact nomatch h'

end Found.Pnp2712

#print axioms Found.Pnp2712.map_app'
#print axioms Found.Pnp2712.read_ext
#print axioms Found.Pnp2712.map_ext_mem
#print axioms Found.Pnp2712.pts_wires
#print axioms Found.Pnp2712.len_cstC
#print axioms Found.Pnp2712.pts_lt
#print axioms Found.Pnp2712.pts_len
