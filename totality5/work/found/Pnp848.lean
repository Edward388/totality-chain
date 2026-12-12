/-
  T330 piece 848. found/Pnp848 -- the feed of the check circuit (route (a)-3: in the violation
  circuit the check K reads the q table reads at its inputs 0, ..., q - 1 and the original inputs
  at q, q + 1, ...).

  kfe q B b oT sends input j < q to wire B + (j b + oT) (the output oT of the j-th copy of a table
  circuit of b wires placed from B) and input q + l to the original input l (kfe_lt, kfe_ge); it
  is defined by recursion on q, without subtraction. With oT < b it reads only wires below B + q b
  (feed_kfe). In the violation circuit viol A Tb fs (kfe |fs| |A| |Tb| oT) K, output wire oK of K
  is K run on an input z whose first |fs| values are the table reads and whose later values are
  the original inputs (viol_check).
    * kfe; ar1, kfe_lt, kfe_ge, feed_kfe, len_base, viol_check.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp842

namespace Found.Pnp848

open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp833 (FeedOK)
open Found.Pnp836 (copies len_copies)
open Found.Pnp839 (nthF)
open Found.Pnp842 (viol viol_out viol_feed)
open Found.Pnp763 (len_app')

def kfe : Nat -> Nat -> Nat -> Nat -> Nat -> Sum Nat Nat
  | 0, _, _, _, j => .inl j
  | _ + 1, B, _, oT, 0 => .inr (B + oT)
  | q + 1, B, b, oT, j + 1 => kfe q (B + b) b oT j

theorem ar1 (b c d : Nat) : b + (c + d) = c + b + d := by lib_nat

theorem kfe_lt : forall (q B b oT j : Nat), j < q -> kfe q B b oT j = .inr (B + (j * b + oT))
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, B, b, oT, 0, _ => by
    show Sum.inr (B + oT) = Sum.inr (B + (0 * b + oT))
    rw [Nat.zero_mul, Nat.zero_add]
  | q + 1, B, b, oT, j + 1, h => by
    show kfe q (B + b) b oT j = _
    rw [kfe_lt q (B + b) b oT j (Nat.lt_of_succ_lt_succ h), Nat.succ_mul, Nat.add_assoc B b]
    exact congrArg (fun z => Sum.inr (B + z)) (ar1 b (j * b) oT)

theorem kfe_ge : forall (q B b oT l : Nat), kfe q B b oT (q + l) = .inl l
  | 0, _, _, _, l => by rw [Nat.zero_add]; rfl
  | q + 1, B, b, oT, l => by
    rw [Nat.add_right_comm]
    exact kfe_ge q (B + b) b oT l

theorem feed_kfe : forall (q B b oT : Nat), oT < b -> FeedOK (B + q * b) (kfe q B b oT)
  | 0, _, _, _, _, j, w, h => by
    have h' : (Sum.inl j : Sum Nat Nat) = Sum.inr w := h
    cases h'
  | q + 1, B, b, oT, hb, 0, w, h => by
    have h' : (Sum.inr (B + oT) : Sum Nat Nat) = Sum.inr w := h
    cases h'
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb B) (Nat.add_le_add_right (Nat.le_add_right B (q * b)) b)
  | q + 1, B, b, oT, hb, j + 1, w, h => by
    have := feed_kfe q (B + b) b oT hb j w h
    rw [Nat.succ_mul, Nat.add_comm (q * b) b, ← Nat.add_assoc]
    exact this

theorem len_base (A Tb : Circ) (fs : List (Nat -> Sum Nat Nat)) :
    (A ++ copies Tb A.length fs).length = A.length + fs.length * Tb.length := by
  rw [len_app', len_copies]

theorem viol_check (x : Nat -> Bool) (A Tb : Circ) (fs : List (Nat -> Sum Nat Nat))
    (hf : forall f, List.Mem f fs -> FeedOK A.length f) (oT : Nat) (ho : oT < Tb.length) (K : Circ) (oK : Nat) :
    Exists fun z : Nat -> Bool =>
      rdW (evalC x (viol A Tb fs (kfe fs.length A.length Tb.length oT) K))
        ((A ++ copies Tb A.length fs).length + oK) = rdW (evalC z K) oK /\
      (forall j, j < fs.length -> z j = rdW (evalC (fun i => rdV x (evalC x A) (nthF fs j i)) Tb) oT) /\
      (forall l, z (fs.length + l) = x l) := by
  have hF : FeedOK (A ++ copies Tb A.length fs).length (kfe fs.length A.length Tb.length oT) := by
    rw [len_base]; exact feed_kfe fs.length A.length Tb.length oT ho
  refine ⟨fun j => rdV x (evalC x (A ++ copies Tb A.length fs)) (kfe fs.length A.length Tb.length oT j),
    viol_out x A Tb fs _ K hF oK, ?_, ?_⟩
  · intro j hj
    show rdV x _ (kfe fs.length A.length Tb.length oT j) = _
    rw [kfe_lt fs.length A.length Tb.length oT j hj]
    exact viol_feed x A Tb fs hf j oT hj ho
  · intro l
    show rdV x _ (kfe fs.length A.length Tb.length oT (fs.length + l)) = x l
    rw [kfe_ge]
    rfl

end Found.Pnp848

#print axioms Found.Pnp848.ar1
#print axioms Found.Pnp848.kfe_lt
#print axioms Found.Pnp848.kfe_ge
#print axioms Found.Pnp848.feed_kfe
#print axioms Found.Pnp848.len_base
#print axioms Found.Pnp848.viol_check
