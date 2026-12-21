/-
  T330 piece 2232. found/Pnp2232 -- completeness of the sum-check protocol (gap reduction, window 5
  side).

  RoundF K d m W hP: the honest prover hP (prefix of random points -> coefficient list) sends in every
  round the true round polynomial, with at most d + 1 coefficients, and stays honest after every first
  point. With the true claim sumB m W the verifier accS accepts every random string of length m
  (sc_complete). An honest prover also witnesses HasRound (round_has), so soundness (Pnp2231.sc_sound)
  and completeness speak about the same W.
    * RoundF, ble_le, sc_complete, round_has.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2231

namespace Found.Pnp2232

set_option autoImplicit false

open DetChain
open LibPoly (ev)
open Found.Pnp2226 (sumB)
open Found.Pnp2231 (HasRound accS sub_self')

variable {R : Type} (K : CRing R)

/-- The honest prover sends the true round polynomials. -/
def RoundF (d : Nat) : Nat -> (List R -> R) -> (List R -> List R) -> Prop
  | 0, _, _ => True
  | m + 1, W, hP => (hP []).length <= d + 1 /\ (forall X, ev K (hP []) X = sumB K m (fun xs => W (X :: xs))) /\
      forall r, RoundF d m (fun xs => W (r :: xs)) (fun pre => hP (r :: pre))

theorem ble_le : forall a b : Nat, a <= b -> Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => ble_le a b (Nat.le_of_succ_le_succ h)

theorem sc_complete (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : Nat) :
    forall (m : Nat) (W : List R -> R) (hP : List R -> List R), RoundF K d m W hP ->
      forall rs : List R, rs.length = m -> accS K deq d m W hP (sumB K m W) rs = true
  | 0, W, _, _, _, _ => (hdeq _).2 (sub_self' K (W []))
  | _ + 1, _, _, _, [], hl => Nat.noConfusion hl
  | m + 1, W, hP, hR, r :: rs, hl => by
    show (Nat.ble (hP []).length (d + 1) &&
        deq (K.add (K.add (ev K (hP []) K.zero) (ev K (hP []) K.one))
          (K.neg (K.add (sumB K m (fun xs => W (K.zero :: xs))) (sumB K m (fun xs => W (K.one :: xs))))))) &&
      accS K deq d m (fun xs => W (r :: xs)) (fun pre => hP (r :: pre)) (ev K (hP []) r) rs = true
    rw [ble_le _ _ hR.1, hR.2.1 K.zero, hR.2.1 K.one, sub_self' K, (hdeq K.zero).2 rfl, hR.2.1 r]
    exact sc_complete deq hdeq d m _ _ (hR.2.2 r) rs (Nat.succ.inj hl)

theorem round_has (d : Nat) : forall (m : Nat) (W : List R -> R) (hP : List R -> List R),
    RoundF K d m W hP -> HasRound K d m W
  | 0, _, _, _ => True.intro
  | m + 1, _, hP, hR => And.intro (Exists.intro (hP []) (And.intro hR.1 hR.2.1))
      (fun r => round_has d m _ _ (hR.2.2 r))

end Found.Pnp2232

#print axioms Found.Pnp2232.RoundF
#print axioms Found.Pnp2232.ble_le
#print axioms Found.Pnp2232.sc_complete
#print axioms Found.Pnp2232.round_has
