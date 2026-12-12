/-
  T330 piece 738. found/Pnp738 -- a stack rebuilt from its cells (route (a)-2, step (iv): the local
  rule builds the block map's input window from cells read off predecessor values).

  mkL n f is the stack of height n whose cell e (from the bottom) is f e (top first; an absent cell
  becomes false). If every f e for e < n is present, cellB (mkL n f) e = f e (cell_mkL). A stack is
  determined by its height and its cells (cell_ext, through revL_revL and nthO_ext). So the window
  top b u of a stack u is mkL of its height applied to the cells |bot b u| + e of u (top_mkL), and
  these cells are the ones that Pnp735 reads off predecessor values.
    * oB, mkL; mkL_len, rev_mkL, cell_mkL, revL_revL, nthO_ext, cell_ext, top_cell, top_mkL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp699
import found.Pnp734

namespace Found.Pnp738

open Found.Pnp668 (app_assoc' len_app)
open Found.Pnp671 (bot top top_bot)
open Found.Pnp672 (cellB nthO revL len_revL rev_app nth_app app_nil)
open Found.Pnp699 (nth_hi cell_hi)

def oB : Option Bool -> Bool
  | none => false
  | some x => x

/-- The stack of height n with cells f 0 (bottom), ..., f (n - 1) (top). -/
def mkL (f : Nat -> Option Bool) : Nat -> List Bool
  | 0 => []
  | n + 1 => oB (f n) :: mkL f n

theorem mkL_len (f : Nat -> Option Bool) : forall n, (mkL f n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (mkL_len f n)

theorem rev_mkL (f : Nat -> Option Bool) (n : Nat) : revL (mkL f (n + 1)) = revL (mkL f n) ++ [oB (f n)] := rfl

theorem cell_mkL (f : Nat -> Option Bool) : forall n, (forall e, e < n -> f e = some (oB (f e))) ->
    forall e, e < n -> cellB (mkL f n) e = f e
  | 0, _, e, h => absurd h (Nat.not_lt_zero e)
  | n + 1, hf, e, he => by
    show nthO (revL (mkL f n) ++ [oB (f n)]) e = f e
    cases Nat.lt_or_ge e n with
    | inl hl =>
      rw [nth_app _ _ e (by rw [len_revL, mkL_len]; exact hl)]
      exact cell_mkL f n (fun e' he' => hf e' (Nat.lt_succ_of_lt he')) e hl
    | inr hg =>
      have en : e = n := Nat.le_antisymm (Nat.le_of_lt_succ he) hg
      have q := nth_hi (revL (mkL f n)) [oB (f n)] 0
      rw [Nat.add_zero, len_revL, mkL_len] at q
      rw [en, q]
      exact (hf n (Nat.lt_succ_self n)).symm

theorem revL_revL : forall u : List Bool, revL (revL u) = u
  | [] => rfl
  | x :: u => by
    show revL (revL u ++ [x]) = x :: u
    rw [rev_app, revL_revL u]
    rfl

theorem nthO_ext : forall (A B : List Bool), A.length = B.length ->
    (forall e, e < A.length -> nthO A e = nthO B e) -> A = B
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | x :: A, y :: B, h, hn => by
    have hxy : some x = some y := hn 0 (Nat.succ_pos _)
    cases hxy
    exact congrArg (List.cons x) (nthO_ext A B (Nat.succ.inj h)
      (fun e he => hn (e + 1) (Nat.succ_lt_succ he)))

/-- A stack is determined by its height and its cells. -/
theorem cell_ext (u v : List Bool) (hl : u.length = v.length)
    (hc : forall e, e < u.length -> cellB u e = cellB v e) : u = v := by
  have q : revL u = revL v := nthO_ext (revL u) (revL v) (by rw [len_revL, len_revL]; exact hl)
    (fun e he => hc e (by rw [<- len_revL u]; exact he))
  rw [<- revL_revL u, q, revL_revL]

/-- The cells of the window are cells of the stack above its bottom. -/
theorem top_cell (b : Nat) (u : List Bool) (e : Nat) :
    cellB (top b u) e = cellB u ((bot b u).length + e) := by
  have q := cell_hi (top b u) (bot b u) e
  rw [top_bot] at q
  exact q.symm

/-- The window is rebuilt from the cells above the bottom. -/
theorem top_mkL (b : Nat) (u : List Bool) :
    top b u = mkL (fun e => cellB u ((bot b u).length + e)) (top b u).length := by
  refine cell_ext _ _ (mkL_len _ _).symm (fun e he => ?_)
  rw [cell_mkL _ (top b u).length (fun e' he' => ?_) e he, top_cell]
  rw [<- top_cell]
  obtain ⟨x, hx⟩ := Found.Pnp734.nthO_some (revL (top b u)) e' (by rw [len_revL]; exact he')
  show nthO (revL (top b u)) e' = some (oB (nthO (revL (top b u)) e'))
  rw [hx]
  rfl

end Found.Pnp738

#print axioms Found.Pnp738.mkL_len
#print axioms Found.Pnp738.rev_mkL
#print axioms Found.Pnp738.cell_mkL
#print axioms Found.Pnp738.revL_revL
#print axioms Found.Pnp738.nthO_ext
#print axioms Found.Pnp738.cell_ext
#print axioms Found.Pnp738.top_cell
#print axioms Found.Pnp738.top_mkL
