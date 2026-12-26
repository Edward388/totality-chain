/-
  T330 piece 2856. found/Pnp2856 -- W53s attack (X3), step X3-2: a period-6 gate is a function of its residues
  mod 2 and mod 3. With the structural residues r6 and r3 (r6_rep: x = r6 x + 6 q), a function of period 6 takes at
  x the value it takes at crt (odd x) (r3 x) (per6_crt). On the filter set of the gate masks (Pnp2854.gate_par) the
  parity of a . x is that of a . 1, so every gate there is the function h3 g of the mod 3 residue of a . x alone
  (gate_mod3).
    * r6, r3, r6_rep, r6_lt, odd_six, r3_three, r3_six, per_six, crt0, crt1, crt, crt_small, per6_crt, h3, gate_mod3.
  CIC dependence: none.
-/
import found.Pnp2854
namespace Found.Pnp2856
set_option autoImplicit false
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2852 (allZ)
open Found.Pnp2854 (odd odd_add gm)

def r6 : Nat -> Nat
  | 0 => 0
  | n + 1 => cond (Nat.beq (r6 n) 5) 0 (r6 n + 1)

def r3 : Nat -> Nat
  | 0 => 0
  | n + 1 => cond (Nat.beq (r3 n) 2) 0 (r3 n + 1)

theorem lt6 (v : Nat) (h : v < 6) (P : Nat -> Prop) (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) (p4 : P 4) (p5 : P 5) : P v :=
  match v, h with
  | 0, _ => p0
  | 1, _ => p1
  | 2, _ => p2
  | 3, _ => p3
  | 4, _ => p4
  | 5, _ => p5
  | _ + 6, h => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))))) (Nat.not_succ_le_zero _)

theorem lt3 (v : Nat) (h : v < 3) (P : Nat -> Prop) (p0 : P 0) (p1 : P 1) (p2 : P 2) : P v :=
  match v, h with
  | 0, _ => p0
  | 1, _ => p1
  | 2, _ => p2
  | _ + 3, h => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))) (Nat.not_succ_le_zero _)

theorem r6_lt : forall n, r6 n < 6
  | 0 => Nat.le_of_ble_eq_true rfl
  | n + 1 => lt6 (r6 n) (r6_lt n) (fun v => cond (Nat.beq v 5) 0 (v + 1) < 6)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)

theorem r3_lt : forall n, r3 n < 3
  | 0 => Nat.le_of_ble_eq_true rfl
  | n + 1 => lt3 (r3 n) (r3_lt n) (fun v => cond (Nat.beq v 2) 0 (v + 1) < 3)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)

theorem r6_rep : forall x, Exists fun q => x = r6 x + 6 * q
  | 0 => ⟨0, rfl⟩
  | x + 1 => by
    obtain ⟨q, hq⟩ := r6_rep x
    show Exists fun q => x + 1 = cond (Nat.beq (r6 x) 5) 0 (r6 x + 1) + 6 * q
    have key : forall v, v < 6 -> x = v + 6 * q -> Exists fun q' => x + 1 = cond (Nat.beq v 5) 0 (v + 1) + 6 * q' :=
      fun v hv hx => lt6 v hv (fun v => x = v + 6 * q -> Exists fun q' => x + 1 = cond (Nat.beq v 5) 0 (v + 1) + 6 * q')
        (fun e => ⟨q, by show x + 1 = 1 + 6 * q; rw [e]; lib_nat⟩) (fun e => ⟨q, by show x + 1 = 2 + 6 * q; rw [e]; lib_nat⟩)
        (fun e => ⟨q, by show x + 1 = 3 + 6 * q; rw [e]; lib_nat⟩) (fun e => ⟨q, by show x + 1 = 4 + 6 * q; rw [e]; lib_nat⟩)
        (fun e => ⟨q, by show x + 1 = 5 + 6 * q; rw [e]; lib_nat⟩) (fun e => ⟨q + 1, by show x + 1 = 0 + 6 * (q + 1); rw [e]; lib_nat⟩) hx
    exact key (r6 x) (r6_lt x) hq

theorem odd_six : forall q, odd (6 * q) = false
  | 0 => rfl
  | q + 1 => by
    show odd (6 * q + 6) = false
    rw [odd_add, odd_six q]
    rfl

theorem r3_three (y : Nat) : r3 (y + 3) = r3 y := by
  show cond (Nat.beq (cond (Nat.beq (cond (Nat.beq (r3 y) 2) 0 (r3 y + 1)) 2) 0 (cond (Nat.beq (r3 y) 2) 0 (r3 y + 1) + 1)) 2) 0
    (cond (Nat.beq (cond (Nat.beq (r3 y) 2) 0 (r3 y + 1)) 2) 0 (cond (Nat.beq (r3 y) 2) 0 (r3 y + 1) + 1) + 1) = r3 y
  exact lt3 (r3 y) (r3_lt y) (fun v => cond (Nat.beq (cond (Nat.beq (cond (Nat.beq v 2) 0 (v + 1)) 2) 0 (cond (Nat.beq v 2) 0 (v + 1) + 1)) 2) 0
    (cond (Nat.beq (cond (Nat.beq v 2) 0 (v + 1)) 2) 0 (cond (Nat.beq v 2) 0 (v + 1) + 1) + 1) = v) rfl rfl rfl

theorem r3_six (y : Nat) : forall q, r3 (y + 6 * q) = r3 y
  | 0 => rfl
  | q + 1 => by
    show r3 (y + (6 * q + 6)) = r3 y
    rw [<- Nat.add_assoc, show y + 6 * q + 6 = (y + 6 * q + 3) + 3 from rfl, r3_three, r3_three, r3_six y q]

theorem per_six (f : Nat -> Bool) (hp : forall v, f (v + 6) = f v) (y : Nat) : forall q, f (y + 6 * q) = f y
  | 0 => rfl
  | q + 1 => by
    show f (y + (6 * q + 6)) = f y
    rw [<- Nat.add_assoc, hp, per_six f hp y q]

def crt0 : Nat -> Nat
  | 0 => 0
  | 1 => 4
  | _ + 2 => 2

def crt1 : Nat -> Nat
  | 0 => 3
  | 1 => 1
  | _ + 2 => 5

/-- The residue below 6 with given parity and residue mod 3. -/
def crt (b : Bool) (r : Nat) : Nat := cond b (crt1 r) (crt0 r)

theorem crt_small (v : Nat) (h : v < 6) : crt (odd v) (r3 v) = v :=
  lt6 v h (fun v => crt (odd v) (r3 v) = v) rfl rfl rfl rfl rfl rfl

/-- **A period-6 function is determined by the residues mod 2 and mod 3.** -/
theorem per6_crt (f : Nat -> Bool) (hp : forall v, f (v + 6) = f v) (x : Nat) : f x = f (crt (odd x) (r3 x)) := by
  obtain ⟨q, hq⟩ := r6_rep x
  have hv := r6_lt x
  generalize r6 x = v at hq hv
  subst hq
  rw [per_six f hp, odd_add, odd_six, r3_six]
  have e : xor (odd v) false = odd v := by cases odd v <;> rfl
  rw [e, crt_small v hv]

/-- The mod 3 function of a gate on the filter set. -/
def h3 (m : Nat) (g : Gate) (r : Nat) : Bool := g.2 (crt (odd (lsum g.1 (fun _ => true) m)) r)

/-- **On the filter set every gate is a function of its residue mod 3.** -/
theorem gate_mod3 (m : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (x : Nat -> Bool) (h : allZ m x (gm gs) = true) :
    forall g, List.Mem g gs -> gval m g x = h3 m g (r3 (lsum g.1 x m)) := fun g hg => by
  show g.2 (lsum g.1 x m) = g.2 (crt (odd (lsum g.1 (fun _ => true) m)) (r3 (lsum g.1 x m)))
  rw [per6_crt g.2 (hp g hg) (lsum g.1 x m), Found.Pnp2854.gate_par m gs x h g hg]

end Found.Pnp2856

#print axioms Found.Pnp2856.lt6
#print axioms Found.Pnp2856.lt3
#print axioms Found.Pnp2856.r6_lt
#print axioms Found.Pnp2856.r3_lt
#print axioms Found.Pnp2856.r6_rep
#print axioms Found.Pnp2856.odd_six
#print axioms Found.Pnp2856.r3_three
#print axioms Found.Pnp2856.r3_six
#print axioms Found.Pnp2856.per_six
#print axioms Found.Pnp2856.crt_small
#print axioms Found.Pnp2856.per6_crt
#print axioms Found.Pnp2856.gate_mod3
