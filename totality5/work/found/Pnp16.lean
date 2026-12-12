/-
  T330 piece 16. found/Pnp16 -- cut and paste for local machines (the base of crossing
  sequence arguments; a tool, not used for the main conclusion).

  For the width-W local machine (Pnp10): the cells left of a cut j0 < W evolve from their
  own start and the history of the cut cell j0 only. If two runs agree on the cells left of
  the cut and on the boundary cell at time 0, and the cut cell has the same bits at every
  time before T, then the two runs agree on every cell left of the cut at every time <= T.
  Locality is a property that an oracle machine lacks (an oracle query reads the whole
  tape in one step), so arguments built on it do not relativize; how far they reach is
  recorded in PNP_MAP.md. Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp10
import found.Pnp2

namespace Found.Pnp16

open Found.Pnp1 (read)
open Found.Pnp9 (leftIdx lt_succ_cases)
open Found.Pnp10 (Conf nbC stepW runW gate beq_refl read_ext_k)

theorem run_boundary (delta : List Bool -> Nat -> Bool) (k W t : Nat) (x : Conf) (b : Nat) :
    runW delta k W (t + 1) x W b = false := by
  show gate (Nat.beq W W) _ = false
  rw [beq_refl W]
  rfl

theorem nbC_eq (x y : Conf) (k W j : Nat)
    (hl : forall b, b < k -> x (leftIdx W j) b = y (leftIdx W j) b)
    (hc : forall b, b < k -> x j b = y j b)
    (hr : forall b, b < k -> x (j + 1) b = y (j + 1) b) : nbC x k W j = nbC y k W j := by
  show read (x (leftIdx W j)) 0 k ++ (read (x j) 0 k ++ read (x (j + 1)) 0 k) =
    read (y (leftIdx W j)) 0 k ++ (read (y j) 0 k ++ read (y (j + 1)) 0 k)
  rw [read_ext_k _ _ k hl, read_ext_k _ _ k hc, read_ext_k _ _ k hr]

/-- Cut and paste: the left of the cut depends only on its start and the cut's history. -/
theorem cut (delta : List Bool -> Nat -> Bool) (k W T j0 : Nat) (hj0 : j0 < W) (x y : Conf)
    (h0 : forall j, j < j0 -> forall b, b < k -> x j b = y j b)
    (hW : forall b, b < k -> x W b = y W b)
    (hcol : forall t, t < T -> forall b, b < k -> runW delta k W t x j0 b = runW delta k W t y j0 b) :
    forall t, t < T + 1 -> forall j, j < j0 -> forall b, b < k ->
      runW delta k W t x j b = runW delta k W t y j b := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht j hj b _
    have ht' : t < T := Nat.lt_of_succ_lt_succ ht
    have ih' := ih (Nat.lt_succ_of_lt ht')
    have hjW : j < W := Nat.lt_trans hj hj0
    -- the left neighbour: the boundary cell W for j = 0, cell j - 1 otherwise
    have hl : forall b', b' < k -> runW delta k W t x (leftIdx W j) b' = runW delta k W t y (leftIdx W j) b' := by
      intro b' hb'
      cases j with
      | zero =>
        cases t with
        | zero => exact hW b' hb'
        | succ t => exact (run_boundary delta k W t x b').trans (run_boundary delta k W t y b').symm
      | succ j => exact ih' j (Nat.lt_of_succ_lt hj) b' hb'
    have hr : forall b', b' < k -> runW delta k W t x (j + 1) b' = runW delta k W t y (j + 1) b' := by
      intro b' hb'
      exact Or.elim (lt_succ_cases (j + 1) j0 (Nat.succ_lt_succ hj))
        (fun h => ih' (j + 1) h b' hb')
        (fun e => by rw [e]; exact hcol t ht' b' hb')
    show gate (Nat.beq j W) (delta (nbC (runW delta k W t x) k W j) b) =
      gate (Nat.beq j W) (delta (nbC (runW delta k W t y) k W j) b)
    rw [nbC_eq _ _ k W j hl (ih' j hj) hr]

end Found.Pnp16

#print axioms Found.Pnp16.run_boundary
#print axioms Found.Pnp16.nbC_eq
#print axioms Found.Pnp16.cut
