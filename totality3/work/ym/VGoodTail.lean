/-
  ym/VGoodTail — T45, G69: tail minors of a v-good list are nonnegative.
  With x_{-1} = 0 and T(w,w') = x_w x_{w'-1} - x_{w-1} x_{w'}:
    D(u,v) = T(u,v) - T(u+1,v+1)        (y_v = x_{v-1} + x_{v+1}),
    D(u,v) >= 0 for all u < v           (VGoodPair.pair_nn below the length, x_v = 0 above it),
    T(w,w') >= 0 for all w < w'         (T(w,w') = D(w,w') + T(w+1,w'+1), and T = 0 above the list).
  D and T are the two kinds of atoms of the closed-form CB-M certificates. Lean 4 core only, no axioms.
-/
import ym.VGoodPair

namespace VGoodTail

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- x_{w-1}, with x_{-1} = 0 -/
def cm (X : List R) : Nat → R
  | 0 => K.zero
  | w + 1 => co K X w

/-- the tail minor T(w,w') = x_w x_{w'-1} - x_{w-1} x_{w'} -/
def tt (X : List R) (w w' : Nat) : R :=
  K.add (K.mul (co K X w) (cm K X w')) (K.neg (K.mul (cm K X w) (co K X w')))

theorem yv_eq (X : List R) : ∀ v, VGoodPair.yv K X v = K.add (cm K X v) (co K X (v + 1))
  | 0 => by
    show co K X 1 = K.add K.zero (co K X 1)
    lib_ring
  | _ + 1 => rfl

/-- D(u,v) = T(u,v) - T(u+1,v+1) -/
theorem dp_eq (X : List R) (u v : Nat) :
    VGoodPair.dp K X u v = K.add (tt K X u v) (K.neg (tt K X (u + 1) (v + 1))) := by
  unfold VGoodPair.dp
  rw [yv_eq K X v, yv_eq K X u]
  show _ = K.add (K.add (K.mul (co K X u) (cm K X v)) (K.neg (K.mul (cm K X u) (co K X v))))
    (K.neg (K.add (K.mul (co K X (u + 1)) (co K X v)) (K.neg (K.mul (co K X u) (co K X (v + 1))))))
  lib_ring

theorem yv_nn (X : List R) (hg : L1Full.Good K O X) : ∀ v, O.le K.zero (VGoodPair.yv K X v)
  | 0 => hg.1 1
  | v + 1 => TopLC.add_nn K O _ _ (hg.1 v) (hg.1 (v + 2))

/-- D(u, u+k+1) >= 0 for every u, k -/
theorem pair_all (X : List R) (hg : L1Full.Good K O X) (u k : Nat) :
    O.le K.zero (VGoodPair.dp K X u (u + k + 1)) := by
  cases Nat.lt_or_ge X.length (u + k + 1) with
  | inl h =>
    have z : co K X (u + k + 1) = K.zero := HeatLR.co_out K X _ (Nat.le_of_lt h)
    unfold VGoodPair.dp
    rw [z]
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ (hg.1 u) (yv_nn K O X hg (u + k + 1))) (TripleE.le_of_eq' K O _ _ ?_)
    lib_ring
  | inr h => exact VGoodPair.pair_nn K O X hg k u h

/-- T(w, w+k+1) >= 0, by induction on the distance m to the top -/
theorem tail_nn_aux (X : List R) (hg : L1Full.Good K O X) (k : Nat) :
    ∀ (m w : Nat), X.length + 1 ≤ w + m → O.le K.zero (tt K X w (w + k + 1))
  | 0, 0, h => absurd h (Nat.not_succ_le_zero _)
  | 0, w0 + 1, h => by
    have z1 : co K X (w0 + 1) = K.zero := HeatLR.co_out K X _ (Nat.le_trans (Nat.le_succ _) h)
    have z2 : co K X w0 = K.zero := HeatLR.co_out K X _ (Nat.le_of_succ_le_succ h)
    show O.le K.zero (K.add (K.mul (co K X (w0 + 1)) (cm K X (w0 + 1 + k + 1)))
      (K.neg (K.mul (co K X w0) (co K X (w0 + 1 + k + 1)))))
    rw [z1, z2]
    exact TripleE.le_of_eq' K O _ _ (by lib_ring)
  | m + 1, w, h => by
    have h' : X.length + 1 ≤ w + 1 + m := Nat.le_trans h (Nat.le_of_eq (by lib_nat))
    have ih := tail_nn_aux X hg k m (w + 1) h'
    rw [show w + 1 + k + 1 = w + k + 1 + 1 by lib_nat] at ih
    have dnn := pair_all K O X hg w k
    have e := dp_eq K X w (w + k + 1)
    refine O.le_trans _ _ _ (TopLC.add_nn K O _ _ dnn ih) (TripleE.le_of_eq' K O _ _ ?_)
    rw [e]
    lib_ring

/-- **tail minors of v-good lists**: T(w, w+k+1) >= 0 -/
theorem tail_nn (X : List R) (hg : L1Full.Good K O X) (w k : Nat) : O.le K.zero (tt K X w (w + k + 1)) :=
  tail_nn_aux K O X hg k (X.length + 1) w (Nat.le_add_left _ _)

end VGoodTail

#print axioms VGoodTail.yv_eq
#print axioms VGoodTail.dp_eq
#print axioms VGoodTail.pair_all
#print axioms VGoodTail.tail_nn_aux
#print axioms VGoodTail.tail_nn
