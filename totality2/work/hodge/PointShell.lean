/-
  hodge/PointShell.lean — HODGE cell HB-0: the one-point triangulation ptT z (hodge/TriangPt0: complex [[0]], every
  simplex the constant point z) stays uniformly away from 0 when some coordinate of z is a nonzero complex number:
  ShellOn ((ptT z).sig [0]) with r the bound of that coordinate. The sum of the squared moduli is at least each term.
    fold_mono, fold_ge   a left fold of nonnegative rationals is at least its start, and at least start + each term
    mem_g, all_nn        |c_n|^2 is in the list of squared moduli of z at n, and all its entries are nonnegative
    shell_pt             the statement
  Lean 4 core plus hodge/TriangPt0, hodge/QLe, ns/ShiftSum, stmt/hodgef/TriangS. Proofs by hand.
-/
import hodge.TriangPt0
import hodge.QLe
import ns.ShiftSum
import stmt.hodgef.TriangS

namespace PointShell
open Open.HodgeF LibRat Open.RQ LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **A left fold of nonnegative rationals is at least its start.** -/
theorem fold_mono : ∀ (l : List Q) (a : Q), (∀ x, x ∈ l → ratPos.nn x) → ratPos.nn (A (l.foldl addQ a) (N a))
  | [], a, _ => ShiftSum.nn_eq _ ratR.zero (by show A a (N a) = ratR.zero; lib_ring) ratPos.nn_zero
  | x :: l, a, h => by
    have ih := fold_mono l (A a x) (fun y hy => h y (List.Mem.tail _ hy))
    have hx := h x (List.Mem.head _)
    show ratPos.nn (A (l.foldl addQ (A a x)) (N a))
    generalize l.foldl addQ (A a x) = F at ih ⊢
    exact ShiftSum.nn_eq _ (A (A F (N (A a x))) x) (by lib_ring) (ratPos.nn_add _ _ ih hx)

/-- **A left fold of nonnegative rationals is at least start + each term.** -/
theorem fold_ge : ∀ (l : List Q) (a : Q), (∀ x, x ∈ l → ratPos.nn x) → ∀ y, y ∈ l →
    ratPos.nn (A (l.foldl addQ a) (N (A a y)))
  | [], _, _, _, hy => nomatch hy
  | x :: l, a, h, y, hy => by
    show ratPos.nn (A (l.foldl addQ (A a x)) (N (A a y)))
    cases hy with
    | head _ => exact fold_mono l (A a x) (fun z hz => h z (List.Mem.tail _ hz))
    | tail _ hy' =>
      have ih := fold_ge l (A a x) (fun z hz => h z (List.Mem.tail _ hz)) y hy'
      have hx := h x (List.Mem.head _)
      generalize l.foldl addQ (A a x) = F at ih ⊢
      exact ShiftSum.nn_eq _ (A (A F (N (A (A a x) y))) x) (by lib_ring) (ratPos.nn_add _ _ ih hx)

/-- **|c_n|^2 is in the list of squared moduli of z at n.** -/
theorem mem_g (n : Nat) {c : CR} : ∀ {z : List CR}, c ∈ z → gnorm2 (c n) ∈ (z.map (fun c => c n)).map gnorm2
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ h => List.Mem.tail _ (mem_g n h)

/-- **All squared moduli are nonnegative.** -/
theorem all_nn : ∀ (l : List GQ) (x : Q), x ∈ l.map gnorm2 → ratPos.nn x
  | [], _, h => nomatch h
  | a :: l, x, h => by
    cases h with
    | head _ => exact TriangPt0.nn_g a
    | tail _ h' => exact all_nn l x h'

/-- **The one-point triangulation of a point with a nonzero coordinate stays away from 0.** -/
theorem shell_pt (z : List CR) (c : CR) (hc : c ∈ z) (hne : NeZeroC c) :
    ShellOn ((TriangPt0.ptT z).sig [0]) := by
  obtain ⟨e, he, N0, hN⟩ := hne
  refine ⟨e, he, fun t _ => ⟨N0, fun n hn => ?_⟩⟩
  show leQ (mulQ e e) (sumQL ((z.map (fun c => c n)).map gnorm2))
  apply QLe.le_of_nn_sub
  have h1 := QLe.nn_sub_of_le (hN n hn)
  have h2 := fold_ge ((z.map (fun c => c n)).map gnorm2) zeroQ (all_nn _) (gnorm2 (c n)) (mem_g n hc)
  show ratPos.nn (A (((z.map (fun c => c n)).map gnorm2).foldl addQ zeroQ) (N (M e e)))
  have h1' : ratPos.nn (A (gnorm2 (c n)) (N (M e e))) := h1
  generalize ((z.map (fun c => c n)).map gnorm2).foldl addQ zeroQ = S at h2 ⊢
  generalize gnorm2 (c n) = g at h1' h2
  generalize M e e = E at h1' ⊢
  exact ShiftSum.nn_eq _ (A (A S (N (A zeroQ g))) (A g (N E))) (by
    show A S (N E) = A (A S (N (A ratR.zero g))) (A g (N E))
    lib_ring) (ratPos.nn_add _ _ h2 h1')

end PointShell

#print axioms PointShell.fold_mono
#print axioms PointShell.fold_ge
#print axioms PointShell.mem_g
#print axioms PointShell.all_nn
#print axioms PointShell.shell_pt
