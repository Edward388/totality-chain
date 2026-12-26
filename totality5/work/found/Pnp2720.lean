/-
  T330 piece 2720. found/Pnp2720 -- H67 path (i), piece K6f-16b: copying the chosen point onto wires.
  The round of Pnp2718 ends with k bit formulas B i of the chosen point yc. copyC B k appends them as k gates, so after
  the round circuit R the wires |R| .. |R| + k - 1 hold yc (copy_val; ofF builds a list from index 0 up, bitAt_rec
  rebuilds a point from its bits). The fixed wire list rngC |R| (zs k) reads yc back from any later values
  (copy_read), so it serves as the point wires of the next round, and it does not depend on yc.
    * ofF, mapL_ofF, bitAt_rec, rng_len, copyC, copy_val, copy_read.
  CIC dependence: none.
-/
import found.Pnp2719
namespace Found.Pnp2720
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB)
open Found.Pnp2699 (ptF)
open Found.Pnp2711 (rngC)
open Found.Pnp2718 (bitAt)

/-- The list h 0, h 1, ..., h (k - 1). -/
def ofF {A : Type} (h : Nat -> A) : Nat -> List A
  | 0 => []
  | k + 1 => h 0 :: ofF (fun i => h (i + 1)) k

theorem mapL_ofF {A B : Type} (e : A -> B) : forall (k : Nat) (h : Nat -> A), mapL e (ofF h k) = ofF (fun i => e (h i)) k
  | 0, _ => rfl
  | k + 1, h => congrArg (e (h 0) :: ·) (mapL_ofF e k (fun i => h (i + 1)))

theorem ofF_ext {A : Type} : forall (k : Nat) (h1 h2 : Nat -> A), (forall i, i < k -> h1 i = h2 i) -> ofF h1 k = ofF h2 k
  | 0, _, _, _ => rfl
  | k + 1, h1, h2, h => by
    show h1 0 :: ofF (fun i => h1 (i + 1)) k = h2 0 :: ofF (fun i => h2 (i + 1)) k
    rw [h 0 (Nat.succ_pos k), ofF_ext k _ _ (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem bitAt_rec : forall (y : List Bool), ofF (bitAt y) y.length = y
  | [] => rfl
  | b :: y => congrArg (b :: ·) (bitAt_rec y)

theorem rng_len : forall (K : Nat) (y : List Bool) (k : Nat), y.length = k -> rngC K y = rngC K (Found.Pnp2654.zs k)
  | _, [], 0, _ => rfl
  | _, [], _ + 1, h => Nat.noConfusion h
  | _, _ :: _, 0, h => Nat.noConfusion h
  | K, _ :: y, k + 1, h => congrArg (K :: ·) (rng_len (K + 1) y k (Nat.succ.inj h))

theorem mem_ofF {A : Type} (P : A -> Prop) : forall (k : Nat) (h : Nat -> A), (forall i, P (h i)) -> forall a, List.Mem a (ofF h k) -> P a
  | 0, _, _, _, hm => nomatch hm
  | k + 1, h, hp, a, hm => by
    cases hm with
    | head => exact hp 0
    | tail _ hm' => exact mem_ofF P k (fun i => h (i + 1)) (fun i => hp (i + 1)) a hm'

/-- The copy gates. -/
def copyC (B : Nat -> V) (k : Nat) : Circ := ofF B k

/-- **The copy wires hold the chosen point.** -/
theorem copy_val (x : Nat -> Bool) (vs : List Bool) (B : Nat -> V) (hB : forall i, RB vs.length (B i)) (yc : List Bool)
    (hv : forall i, i < yc.length -> evV (rdV x vs) (B i) = bitAt yc i) :
    accC x vs (copyC B yc.length) = vs ++ yc := by
  unfold copyC
  rw [Found.Pnp2696.acc_flat x vs _ (mem_ofF (RB vs.length) yc.length B hB), mapL_ofF,
    ofF_ext yc.length _ (bitAt yc) hv, bitAt_rec]

/-- **The fixed wire list reads the copied point.** -/
theorem copy_read (x : Nat -> Bool) (vs yc rest : List Bool) (k : Nat) (hk : yc.length = k) :
    mapL (evV (rdV x (vs ++ (yc ++ rest)))) (ptF (rngC vs.length (Found.Pnp2654.zs k))) = yc := by
  rw [<- rng_len vs.length yc k hk]
  exact Found.Pnp2711.read_rng x yc vs rest

end Found.Pnp2720

#print axioms Found.Pnp2720.mapL_ofF
#print axioms Found.Pnp2720.ofF_ext
#print axioms Found.Pnp2720.bitAt_rec
#print axioms Found.Pnp2720.rng_len
#print axioms Found.Pnp2720.mem_ofF
#print axioms Found.Pnp2720.copy_val
#print axioms Found.Pnp2720.copy_read
