/-
  T330 piece 2320. found/Pnp2320 -- the number of wires of the compiled circuit (cell 3, ACC0 formulas as circuits 4).

  The counting block over k children with modulus m has m + k m + 1 wires (len_modC). Every other gate takes one
  wire. So if every modulus in f is at most M, the circuit compA n f has at most (mz f + 1)^2 (M + 2) wires, where
  mz is the nesting measure of the description of Pnp821 (wires_le; the list version wiresL_le, and the number of
  children of a list is at most mzL). In particular the number of wires is polynomial in the description length.
    * len_lay, len_modC, lenL, len_outs, sq_split, bnd_neg, bnd_gate, bnd_mod, wires_le, wiresL_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2319
import found.Pnp827
import lib.Semi

namespace Found.Pnp2320

set_option autoImplicit false

open Found.Pnp815 (AF AFL)
open Found.Pnp821 (mz mzL)
open Found.Pnp827 (modLe modLeL)
open Found.Pnp2317 (genF len_genF)
open Found.Pnp2318 (lay modC endP init0 gate)
open Found.Pnp2319 (compA compL)
open Found.Pnp650 (len_app)

theorem len_lay (m : Nat) : forall (p : Nat) (os : List Nat), (lay m p os).length = os.length * m
  | _, [] => (Nat.zero_mul m).symm
  | p, o :: os => by
    show (genF (gate m p o) m ++ lay m (p + m) os).length = (os.length + 1) * m
    rw [len_app, len_genF, len_lay m (p + m) os, Nat.succ_mul, Nat.add_comm]

theorem len_modC (m p0 : Nat) (os : List Nat) : (modC m p0 os).length = m + os.length * m + 1 := by
  show (genF init0 m ++ lay m p0 os ++ _).length = _
  rw [len_app, len_app, len_genF, len_lay]
  rfl

def lenL : AFL -> Nat
  | .nil => 0
  | .cons _ l => lenL l + 1

theorem len_outs : forall (l : AFL) (n : Nat), (compL n l).2.length = lenL l
  | .nil, _ => rfl
  | .cons _ l, _ => congrArg Nat.succ (len_outs l _)

theorem sq_split (p q c : Nat) : p * p * c + q * q * c <= (p + q) * (p + q) * c := by
  rw [show (p + q) * (p + q) * c = p * p * c + q * q * c + 2 * p * q * c by lib_nat]
  exact Nat.le_add_right _ _

theorem bnd_neg (w a K : Nat) (h : w <= (a + 1) * (a + 1) * (K + 2)) : w + 1 <= (a + 1 + 1) * (a + 1 + 1) * (K + 2) := by
  rw [show (a + 1 + 1) * (a + 1 + 1) * (K + 2) = (a + 1) * (a + 1) * (K + 2) + (2 * a * K + 3 * K + 4 * a + 5 + 1) by lib_nat]
  exact Nat.add_le_add h (Nat.le_add_left 1 _)

theorem bnd_gate (w L K : Nat) (h : w <= L * L * (K + 2)) : w + 1 <= (L + 1 + 1) * (L + 1 + 1) * (K + 2) := by
  rw [show (L + 1 + 1) * (L + 1 + 1) * (K + 2) = L * L * (K + 2) + (4 * L * K + 8 * L + 4 * K + 7 + 1) by lib_nat]
  exact Nat.add_le_add h (Nat.le_add_left 1 _)

theorem bnd_mod (w L K m k : Nat) (h : w <= L * L * (K + 2)) (hm : m <= K) (hk : k <= L) :
    w + (m + k * m + 1) <= (L + 1 + 1) * (L + 1 + 1) * (K + 2) := by
  have h1 : m + k * m + 1 <= K + L * K + 1 :=
    Nat.add_le_add_right (Nat.add_le_add hm (Nat.le_trans (Nat.mul_le_mul_right m hk) (Nat.mul_le_mul_left L hm))) 1
  rw [show (L + 1 + 1) * (L + 1 + 1) * (K + 2) = L * L * (K + 2) + (K + L * K + 1) + (3 * L * K + 8 * L + 3 * K + 7) by lib_nat]
  exact Nat.le_trans (Nat.add_le_add h h1) (Nat.le_add_right _ _)

mutual
theorem wires_le (M : Nat) : forall (f : AF) (n : Nat), modLe M f ->
    (compA n f).1.length <= (mz f + 1) * (mz f + 1) * (M + 2)
  | .var _, _, _ => by
    show 1 <= 1 * 1 * (M + 2)
    exact Nat.succ_le_succ (Nat.zero_le _)
  | .neg f, n, h => by
    show ((compA n f).1 ++ _).length <= (mz f + 1 + 1) * (mz f + 1 + 1) * (M + 2)
    rw [len_app]
    exact bnd_neg _ _ _ (wires_le M f n h)
  | .andG l, n, h => by
    show ((compL n l).1 ++ _).length <= (mzL l + 1 + 1) * (mzL l + 1 + 1) * (M + 2)
    rw [len_app]
    exact bnd_gate _ _ _ (wiresL_le M l n h).1
  | .orG l, n, h => by
    show ((compL n l).1 ++ _).length <= (mzL l + 1 + 1) * (mzL l + 1 + 1) * (M + 2)
    rw [len_app]
    exact bnd_gate _ _ _ (wiresL_le M l n h).1
  | .modG 0 l, n, h => by
    show ((compL n l).1 ++ _).length <= (mzL l + 1 + 1) * (mzL l + 1 + 1) * (M + 2)
    rw [len_app]
    exact bnd_gate _ _ _ (wiresL_le M l n h.2).1
  | .modG (m + 1) l, n, h => by
    show ((compL n l).1 ++ modC (m + 1) _ (compL n l).2).length <= (mzL l + 1 + 1) * (mzL l + 1 + 1) * (M + 2)
    rw [len_app, len_modC, len_outs]
    have hw := wiresL_le M l n h.2
    exact bnd_mod _ _ _ _ _ hw.1 h.1 hw.2

theorem wiresL_le (M : Nat) : forall (l : AFL) (n : Nat), modLeL M l ->
    (compL n l).1.length <= mzL l * mzL l * (M + 2) /\ lenL l <= mzL l
  | .nil, _, _ => And.intro (Nat.zero_le _) (Nat.le_refl 0)
  | .cons f l, n, h => by
    have h1 := wires_le M f n h.1
    have h2 := wiresL_le M l (n + (compA n f).1.length) h.2
    refine And.intro ?_ ?_
    · show ((compA n f).1 ++ (compL _ l).1).length <= (mz f + mzL l + 1) * (mz f + mzL l + 1) * (M + 2)
      rw [len_app, show mz f + mzL l + 1 = (mz f + 1) + mzL l by lib_nat]
      exact Nat.le_trans (Nat.add_le_add h1 h2.1) (sq_split _ _ _)
    · show lenL l + 1 <= mz f + mzL l + 1
      exact Nat.succ_le_succ (Nat.le_trans h2.2 (Nat.le_add_left _ _))
end

end Found.Pnp2320
#print axioms Found.Pnp2320.len_lay
#print axioms Found.Pnp2320.len_modC
#print axioms Found.Pnp2320.lenL
#print axioms Found.Pnp2320.len_outs
#print axioms Found.Pnp2320.sq_split
#print axioms Found.Pnp2320.bnd_neg
#print axioms Found.Pnp2320.bnd_gate
#print axioms Found.Pnp2320.bnd_mod
#print axioms Found.Pnp2320.wires_le
#print axioms Found.Pnp2320.wiresL_le
