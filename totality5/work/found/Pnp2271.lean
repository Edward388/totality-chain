/-
  T330 piece 2271. found/Pnp2271 -- coefficient lists padded to a fixed length.

  The prover tables of the sum-check verifier give coefficient lists of varying length; in the proof bit
  string each list is stored with exactly dv + 1 entries. padE z n l pads l with z (or cuts it) to length n
  (len_padE). Padding with zeros does not change the value of a list of length at most n at any point
  (ev_padE). So if the sum-check verifier accepts with prover table P, it also accepts with the padded
  table (accS_pad): along the read prefixes the lengths are at most dv + 1 (the verifier checks this), the
  padded lists have length exactly dv + 1 and the same values.
    * padE, len_padE, ev_padE, accS_pad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2270

namespace Found.Pnp2271

set_option autoImplicit false

open DetChain
open LibPoly (ev)
open Found.Pnp2231 (accS and_l and_r)

variable {R : Type} (K : CRing R)

def padE (z : R) : Nat -> List R -> List R
  | 0, _ => []
  | n + 1, [] => z :: padE z n []
  | n + 1, a :: l => a :: padE z n l

theorem len_padE (z : R) : forall (n : Nat) (l : List R), (padE z n l).length = n
  | 0, _ => rfl
  | n + 1, [] => congrArg Nat.succ (len_padE z n [])
  | n + 1, _ :: l => congrArg Nat.succ (len_padE z n l)

theorem ev_padE (x : R) : forall (n : Nat) (l : List R), l.length <= n -> ev K (padE K.zero n l) x = ev K l x
  | 0, [], _ => rfl
  | 0, _ :: _, h => nomatch h
  | n + 1, [], _ => by
    show K.add K.zero (K.mul x (ev K (padE K.zero n []) x)) = K.zero
    rw [ev_padE x n [] (Nat.zero_le n)]
    show K.add K.zero (K.mul x K.zero) = K.zero
    rw [K.zero_add, mul_zero K]
  | n + 1, a :: l, h => by
    show K.add a (K.mul x (ev K (padE K.zero n l) x)) = K.add a (K.mul x (ev K l x))
    rw [ev_padE x n l (Nat.le_of_succ_le_succ h)]

theorem accS_pad (deq : R -> Bool) (d : Nat) : forall (m : Nat) (W : List R -> R) (P : List R -> List R) (c : R)
    (rs : List R), accS K deq d m W P c rs = true ->
      accS K deq d m W (fun pre => padE K.zero (d + 1) (P pre)) c rs = true
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, [], h => nomatch h
  | m + 1, W, P, c, r :: rs, h => by
    have h1 := and_l _ _ h
    have h2 := and_r _ _ h
    have hb := and_l _ _ h1
    have hd := and_r _ _ h1
    have hl : (P []).length <= d + 1 := Nat.le_of_ble_eq_true hb
    have ih := accS_pad deq d m (fun xs => W (r :: xs)) (fun pre => P (r :: pre)) (ev K (P []) r) rs h2
    show ((Nat.ble (padE K.zero (d + 1) (P [])).length (d + 1) &&
        deq (K.add (K.add (ev K (padE K.zero (d + 1) (P [])) K.zero) (ev K (padE K.zero (d + 1) (P [])) K.one)) (K.neg c))) &&
      accS K deq d m (fun xs => W (r :: xs)) (fun pre => padE K.zero (d + 1) (P (r :: pre)))
        (ev K (padE K.zero (d + 1) (P [])) r) rs) = true
    rw [len_padE, ev_padE K K.zero (d + 1) (P []) hl, ev_padE K K.one (d + 1) (P []) hl,
      ev_padE K r (d + 1) (P []) hl, hd, ih, Nat.ble_eq_true_of_le (Nat.le_refl (d + 1))]
    rfl

end Found.Pnp2271

#print axioms Found.Pnp2271.padE
#print axioms Found.Pnp2271.len_padE
#print axioms Found.Pnp2271.ev_padE
#print axioms Found.Pnp2271.accS_pad
