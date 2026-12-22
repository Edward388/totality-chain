/-
  T330 piece 2404. found/Pnp2404 -- the universal verifier stays inside its program (cell 3, step (S0')).

  closedB n P (Pnp2367) says every jump target of P is at most n. closed_app, closed_mono, closed_shift: closedB is
  kept by concatenation, by a larger bound, and by a shift (the bound moves with it). pow_closed: closedB (26 k)
  (powP k), by induction on k. u_closed: closedB |uP k| (uP k) = true. u_inside: so every run of uP k from pc 0 to
  its end can be cut to a run that stays inside the program (Pnp2367.runs_inside), the form InNPs asks for.
    * le_ble, closed_app, ins_mono, closed_mono, ins_shift, closed_shift, pow_closed, u_closed, u_inside.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2403
import lib.Semi

namespace Found.Pnp2404

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg)
open Found.Pnp21 (shift Runs)
open Found.Pnp68 (Inside)
open Found.Pnp2367 (insB closedB ble_le and_l and_r)
open Found.Pnp2391 (powP)
open Found.Pnp2398 (frontP)
open Found.Pnp2400 (uB uP uP_len)

theorem le_ble : forall (a b : Nat), a <= b -> Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => le_ble a b (Nat.le_of_succ_le_succ h)

theorem closed_app (n : Nat) (B : List Ins) (hB : closedB n B = true) :
    forall A : List Ins, closedB n A = true -> closedB n (A ++ B) = true
  | [], _ => hB
  | i :: A, h => by
    show (insB n i && closedB n (A ++ B)) = true
    rw [and_l _ _ h, closed_app n B hB A (and_r _ _ h)]
    rfl

theorem ins_mono (n m : Nat) (hm : n <= m) : forall i : Ins, insB n i = true -> insB m i = true
  | .push _ _, _ => rfl
  | .pop _ e z o, h => by
    have h1 := and_l _ _ h
    have h2 := and_l _ _ (and_r _ _ h)
    have h3 := and_r _ _ (and_r _ _ h)
    show (Nat.ble e m && (Nat.ble z m && Nat.ble o m)) = true
    rw [le_ble e m (Nat.le_trans (ble_le e n h1) hm), le_ble z m (Nat.le_trans (ble_le z n h2) hm),
      le_ble o m (Nat.le_trans (ble_le o n h3) hm)]
    rfl
  | .jmp l, h => le_ble l m (Nat.le_trans (ble_le l n h) hm)

theorem closed_mono (n m : Nat) (hm : n <= m) : forall P : List Ins, closedB n P = true -> closedB m P = true
  | [], _ => rfl
  | i :: P, h => by
    show (insB m i && closedB m P) = true
    rw [ins_mono n m hm i (and_l _ _ h), closed_mono n m hm P (and_r _ _ h)]
    rfl

theorem ins_shift (n s : Nat) : forall i : Ins, insB n i = true -> insB (s + n) (shift s i) = true
  | .push _ _, _ => rfl
  | .pop _ e z o, h => by
    have h1 := and_l _ _ h
    have h2 := and_l _ _ (and_r _ _ h)
    have h3 := and_r _ _ (and_r _ _ h)
    show (Nat.ble (s + e) (s + n) && (Nat.ble (s + z) (s + n) && Nat.ble (s + o) (s + n))) = true
    rw [le_ble _ _ (Nat.add_le_add_left (ble_le e n h1) s), le_ble _ _ (Nat.add_le_add_left (ble_le z n h2) s),
      le_ble _ _ (Nat.add_le_add_left (ble_le o n h3) s)]
    rfl
  | .jmp l, h => le_ble _ _ (Nat.add_le_add_left (ble_le l n h) s)

theorem closed_shift (n s : Nat) : forall P : List Ins, closedB n P = true -> closedB (s + n) (P.map (shift s)) = true
  | [], _ => rfl
  | i :: P, h => by
    show (insB (s + n) (shift s i) && closedB (s + n) (P.map (shift s))) = true
    rw [ins_shift n s i (and_l _ _ h), closed_shift n s P (and_r _ _ h)]
    rfl

theorem pow_closed : forall k : Nat, closedB (26 * k) (powP k) = true
  | 0 => rfl
  | k + 1 => by
    show closedB (26 * (k + 1)) (Found.Pnp2391.powStep ++ ((powP k).map (shift 26) ++ [])) = true
    have e : 26 * (k + 1) = 26 + 26 * k := by lib_nat
    have h0 : closedB 26 Found.Pnp2391.powStep = true := rfl
    rw [e]
    exact closed_app _ _ (closed_app _ [] rfl _ (closed_shift (26 * k) 26 (powP k) (pow_closed k)))
      _ (closed_mono 26 (26 + 26 * k) (Nat.le_add_right 26 _) _ h0)

set_option maxRecDepth 20000 in
theorem uB_closed : closedB 1108 uB = true := rfl

theorem u_closed (k : Nat) : closedB (uP k).length (uP k) = true := by
  rw [uP_len]
  have hA : closedB 23 Found.Pnp2398.frontA = true := rfl
  have hFB : closedB 1129 (Found.Pnp2398.frontB 1129) = true := rfl
  have m1 : 23 <= 45 + 26 * (k + 1) + 1108 := by
    have e : 45 + 26 * (k + 1) + 1108 = 23 + (22 + 26 * (k + 1) + 1108) := by lib_nat
    rw [e]
    exact Nat.le_add_right _ _
  have m2 : 23 + 26 * (k + 1) <= 45 + 26 * (k + 1) + 1108 := by
    have e : 45 + 26 * (k + 1) + 1108 = 23 + 26 * (k + 1) + 1130 := by lib_nat
    rw [e]
    exact Nat.le_add_right _ _
  have m3 : 23 + 26 * (k + 1) + 1129 <= 45 + 26 * (k + 1) + 1108 := by
    have e : 45 + 26 * (k + 1) + 1108 = 23 + 26 * (k + 1) + 1129 + 1 := by lib_nat
    rw [e]
    exact Nat.le_add_right _ _
  have cA := closed_mono 23 _ m1 _ hA
  have cP := closed_mono _ _ m2 _ (closed_shift (26 * (k + 1)) 23 (powP (k + 1)) (pow_closed (k + 1)))
  have cB := closed_mono _ _ m3 _ (closed_shift 1129 (23 + 26 * (k + 1)) (Found.Pnp2398.frontB 1129) hFB)
  have cU := closed_shift 1108 (45 + 26 * (k + 1)) uB uB_closed
  have cF : closedB (45 + 26 * (k + 1) + 1108) (frontP k 1129) :=
    closed_app _ _ (closed_app _ _ (closed_app _ [] rfl _ cB) _ cP) _ cA
  exact closed_app _ _ (closed_app _ [] rfl _ cU) _ cF

theorem u_inside (k N : Nat) (x y : Nat -> List Bool) (h : Runs (uP k) N 0 x (uP k).length y) :
    Exists fun N' => N' <= N /\ Runs (uP k) N' 0 x (uP k).length y /\ Inside (uP k) N' (Cfg.mk 0 x) :=
  Found.Pnp2367.runs_inside (uP k) (u_closed k) N x y h

end Found.Pnp2404

#print axioms Found.Pnp2404.le_ble
#print axioms Found.Pnp2404.closed_app
#print axioms Found.Pnp2404.ins_mono
#print axioms Found.Pnp2404.closed_mono
#print axioms Found.Pnp2404.ins_shift
#print axioms Found.Pnp2404.closed_shift
#print axioms Found.Pnp2404.pow_closed
#print axioms Found.Pnp2404.uB_closed
#print axioms Found.Pnp2404.u_closed
#print axioms Found.Pnp2404.u_inside
