/-
  T330 piece 2684. found/Pnp2684 -- H67 path (i), piece K6d-13n: the length of the counter's context string.
  For a point q = (ps, y) whose entries all have length n + 1, the context Qof f q (Pnp2679) has length
  qlen n (|ps| + 1) = 2k + 2 + k (4n + 12) with k = |ps| + 1 (len_Qof): each pair (z, f z) adds 4(n+1) + 8 bits
  (len_pchain). qlen is monotone (qlen_mono), so every point met in t0 rounds (|ps| < t0) has context length below
  qlen n t0 + 1 (qof_lt): the circuit choice of Pnp2682 needs only Qb = qlen n t0 + 1.
    * qlen, pc_id, len_pchain, len_pairsOf, mem_pairsOf, len_app1, mem_app1, len_Qof, qlen_mono, qof_lt.
  CIC dependence: none.
-/
import found.Pnp2682
namespace Found.Pnp2684
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Pnp2629 (pchain)
open Found.Pnp2673 (pairsOf)
open Found.Pnp2679 (Qof)

def qlen (n k : Nat) : Nat := k + k + 2 + k * (4 * n + 12)

theorem pc_id (n A : Nat) : n + 1 + (n + 1) + 2 + 1 + (n + 1 + (n + 1) + 2 + 1) + 2 + A = A + (4 * n + 12) := by lib_nat

theorem len_pchain (n : Nat) : forall ps : List (Prod (List Bool) Bool), (forall p, List.Mem p ps -> p.1.length = n + 1) ->
    (pchain ps).length = ps.length * (4 * n + 12)
  | [], _ => (Nat.zero_mul _).symm
  | p :: ps, h => by
    show (enc (enc p.1 [p.2]) (pchain ps)).length = (ps.length + 1) * (4 * n + 12)
    rw [enc_len, enc_len, h p (.head _), len_pchain n ps (fun p' h' => h p' (.tail _ h')), Nat.succ_mul ps.length (4 * n + 12)]
    show n + 1 + (n + 1) + 2 + 1 + (n + 1 + (n + 1) + 2 + 1) + 2 + ps.length * (4 * n + 12) = _
    exact pc_id n _

theorem len_pairsOf (f : List Bool -> Bool) : forall ys : List (List Bool), (pairsOf f ys).length = ys.length
  | [] => rfl
  | _ :: ys => congrArg (· + 1) (len_pairsOf f ys)

theorem mem_pairsOf (f : List Bool -> Bool) (n : Nat) : forall ys : List (List Bool), (forall y, List.Mem y ys -> y.length = n + 1) ->
    forall p, List.Mem p (pairsOf f ys) -> p.1.length = n + 1
  | [], _, _, h => nomatch h
  | y :: ys, hy, _, .head _ => hy y (.head _)
  | y :: ys, hy, p, .tail _ h => mem_pairsOf f n ys (fun y' h' => hy y' (.tail _ h')) p h

theorem len_app1 : forall (a : List (List Bool)) (b : List Bool), (a ++ [b]).length = a.length + 1
  | [], _ => rfl
  | _ :: a, b => congrArg (· + 1) (len_app1 a b)

theorem mem_app1 (n : Nat) : forall (a : List (List Bool)) (b : List Bool), (forall y, List.Mem y a -> y.length = n + 1) ->
    b.length = n + 1 -> forall y, List.Mem y (a ++ [b]) -> y.length = n + 1
  | [], _, _, hb, _, .head _ => hb
  | [], _, _, _, _, .tail _ h => nomatch h
  | z :: _, _, ha, _, _, .head _ => ha z (.head _)
  | _ :: a, b, ha, hb, y, .tail _ h => mem_app1 n a b (fun y' h' => ha y' (.tail _ h')) hb y h

/-- **The context length.** -/
theorem len_Qof (n : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool))
    (h1 : forall y, List.Mem y q.1 -> y.length = n + 1) (h2 : q.2.length = n + 1) :
    (Qof f q).length = qlen n (q.1.length + 1) := by
  show (enc (tr (pairsOf f (q.1 ++ [q.2])).length) (pchain (pairsOf f (q.1 ++ [q.2])))).length = _
  rw [enc_len, tr_len, len_pchain n _ (mem_pairsOf f n _ (mem_app1 n q.1 q.2 h1 h2)), len_pairsOf, len_app1]
  rfl

theorem qlen_mono (n : Nat) {a b : Nat} (h : a ≤ b) : qlen n a ≤ qlen n b :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h h) 2) (Nat.mul_le_mul_right _ h)

theorem qof_lt (n t0 : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool))
    (h1 : forall y, List.Mem y q.1 -> y.length = n + 1) (h2 : q.2.length = n + 1) (ht : q.1.length < t0) :
    (Qof f q).length < qlen n t0 + 1 := by
  rw [len_Qof n f q h1 h2]
  exact Nat.lt_succ_of_le (qlen_mono n ht)

end Found.Pnp2684

#print axioms Found.Pnp2684.pc_id
#print axioms Found.Pnp2684.len_pchain
#print axioms Found.Pnp2684.len_pairsOf
#print axioms Found.Pnp2684.mem_pairsOf
#print axioms Found.Pnp2684.len_app1
#print axioms Found.Pnp2684.mem_app1
#print axioms Found.Pnp2684.len_Qof
#print axioms Found.Pnp2684.qlen_mono
#print axioms Found.Pnp2684.qof_lt
