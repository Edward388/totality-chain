/-
  T330 piece 2728. found/Pnp2728 -- H67 path (i), piece K6f-18b: the threshold wires of one candidate, locally.
  The local form of Pnp2713.seq_val: the counter spec (Pnp2727.LSpec) and the output wire bound are needed only at
  hash lengths m < M and at the one question (ps, y), and the gadgets are run up to any m <= M (seq_valL).
    * seq_valL.
  CIC dependence: none.
-/
import found.Pnp2727
namespace Found.Pnp2728
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2512 (mapL)
open Found.Pnp2591 (wcnt)
open Found.Pnp2699 (ptF)
open Found.Pnp2713 (chR thrC thrO seqC outW thr_pre)

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat) (W : List (List Nat))
  (ps : List (List Bool)) (y : List Bool) (g : Nat -> List (List Bool)) (hh : Nat) (G0 : Circ)

/-- **The threshold wires of one candidate.** -/
theorem seq_valL (M : Nat) (hC : forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y)) (x : Nat -> Bool)
    (hWk : forall ws, List.Mem ws W -> ws.length = k)
    (hWK : forall ws, List.Mem ws W -> forall w, List.Mem w ws -> w < G0.length)
    (hx : forall z : List Bool, z.length = k -> x (base + Found.Pnp2694.idx z) = f z)
    (hP : W.map (Found.Pnp2712.readW x (evalC x G0)) = ps ++ [y])
    (ho : forall m, m < M -> (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) :
    forall m, m ≤ M -> (Exists fun rest => evalC x (seqC n L l f Cf k base W ps y g hh G0 m) = evalC x G0 ++ rest) /\
      (forall j, j < m -> outW n L l f Cf k base W ps y g hh G0 j < (evalC x (seqC n L l f Cf k base W ps y g hh G0 m)).length /\
        rdW (evalC x (seqC n L l f Cf k base W ps y g hh G0 m)) (outW n L l f Cf k base W ps y g hh G0 j) =
          Nat.ble hh (wcnt (Found.Pnp2644.hitZ j (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L (ps, y))) (g j)))
  | 0, _ => ⟨⟨[], (Found.Owf125.app_nil' _).symm⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | m + 1, hm => by
    obtain ⟨⟨r0, hr0⟩, hold⟩ := seq_valL M hC x hWk hWK hx hP ho hT m (Nat.le_of_succ_le hm)
    generalize hS : seqC n L l f Cf k base W ps y g hh G0 m = S at hr0 hold
    have hS1 : seqC n L l f Cf k base W ps y g hh G0 (m + 1) = thrC n L l f Cf k base W ps y g hh m S := by
      rw [<- hS]; rfl
    obtain ⟨⟨r1, hr1⟩, hout⟩ := thr_pre n L l f Cf k base W ps y g hh x m S (ho m hm)
    rw [hS1]
    refine ⟨⟨r0 ++ r1, by rw [hr1, hr0, Found.Owf140.app_assoc']⟩, ?_⟩
    intro j hj
    cases Nat.lt_or_ge j m with
    | inl hl =>
      obtain ⟨hlt, hv⟩ := hold j hl
      refine ⟨Nat.lt_of_lt_of_le hlt ?_, ?_⟩
      · rw [hr1, Found.Pnp2621.len_app']; exact Nat.le_add_right _ _
      · rw [hr1, Found.Pnp679.nthW_app _ _ _ hlt]; exact hv
    | inr hg =>
      have ej : j = m := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      rw [ej]
      have hoW : outW n L l f Cf k base W ps y g hh G0 m = thrO n L l f Cf k base W ps y g hh m S := by
        rw [<- hS]; rfl
      rw [hoW]
      refine ⟨hout, ?_⟩
      have hG : G0.length ≤ S.length := by
        rw [<- Found.Pnp2697.len_evalC x G0, <- Found.Pnp2697.len_evalC x S, hr0, Found.Pnp2621.len_app']
        exact Nat.le_add_right _ _
      have hP' : W.map (fun ws => mapL (evV (rdV x (evalC x S))) (ptF ws)) = ps ++ [y] := by
        rw [<- hP, hr0]
        exact Found.Pnp2712.map_ext_mem _ _ W (fun ws hws => Found.Pnp2712.read_ext x (evalC x G0) r0 ws
          (fun w hw => by rw [Found.Pnp2697.len_evalC]; exact hWK ws hws w hw))
      exact Found.Pnp2727.thr_gadL n L l m f Cf x S k base W hWk
        (fun ws hws w hw => Nat.lt_of_lt_of_le (hWK ws hws w hw) hG) hx ps y (hC m hm) hP' (ho m hm) (g m) (hT m) hh
end

end Found.Pnp2728

#print axioms Found.Pnp2728.seq_valL
