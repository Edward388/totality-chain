/-
  T330 piece 3494. found/Pnp3494 -- S5 w5_np, step 1: W5-STCONN is read by a finite automaton, one bit at a time.
  The state (c, d, R, N) holds the row c and column d of the next bit inside the current 25-bit layer, the reachable
  set R of the layer (five bits) and the part N of the next reachable set built so far. Bit 25 l + 5 c + d is the edge
  c -> d of layer l, so reading it sets N d when R c holds (stA). inv x k is the state after k bits of x. For c, d < 5,
  inv x (25 l + 5 c + d) has R = rch x l 0 and N e = (some row c' < c reaches e) or (e < d and row c reaches e)
  (inv_at). So after reading all of z, the state has c = d = 0 exactly when |z| is a multiple of 25 and then R 0 is
  W5L z (acc_inv).
    * ltb, ltb_succ, ltb_four, ltb0, mk5, gb, gb5, mk5_congr, St, stA, inv, Rl, Np, np_step, np_row, inv_col, inv_rows, inv_layer, inv_at,
      stp_t, stp_f, dm_spec, accS, beq_dc, c_lt, acc_inv.
  CIC dependence: none.
-/
import found.Pnp3493
import found.Pnp1
namespace Found.Pnp3494
set_option autoImplicit false
open Found.Pnp3492 (orN ed rch)
open Found.Pnp3493 (dmB stp W5L dm_eq)

def ltb : Nat -> Nat -> Bool
  | 0, 0 => false
  | _ + 1, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => ltb a b

theorem ltb_succ : forall e d : Nat, ltb e (d + 1) = (ltb e d || Nat.beq e d)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | e + 1, 0 => by cases e <;> rfl
  | e + 1, d + 1 => ltb_succ e d

theorem ltb_four : forall e : Nat, e < 5 -> (ltb e 4 || Nat.beq e 4) = true
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | e + 5, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 5 e))

def mk5 (f : Nat -> Bool) : List Bool := [f 0, f 1, f 2, f 3, f 4]

def gb : List Bool -> Nat -> Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, i + 1 => gb l i

theorem gb5 (f : Nat -> Bool) : forall e : Nat, e < 5 -> gb (mk5 f) e = f e
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | e + 5, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 5 e))

theorem mk5_congr (f g : Nat -> Bool) (h : forall e, e < 5 -> f e = g e) : mk5 f = mk5 g := by
  show [f 0, f 1, f 2, f 3, f 4] = [g 0, g 1, g 2, g 3, g 4]
  rw [h 0 (Nat.le_of_ble_eq_true rfl), h 1 (Nat.le_of_ble_eq_true rfl), h 2 (Nat.le_of_ble_eq_true rfl),
    h 3 (Nat.le_of_ble_eq_true rfl), h 4 (Nat.le_of_ble_eq_true rfl)]

/-- the automaton state: row, column, reachable set of the layer, next reachable set so far. -/
def St : Type := Prod Nat (Prod Nat (Prod (List Bool) (List Bool)))

def stA (s : St) (b : Bool) : St :=
  match s with
  | (c, d, R, N) =>
    match Nat.beq d 4 with
    | false => (c, d + 1, R, mk5 (fun e => gb N e || (Nat.beq e d && gb R c && b)))
    | true =>
      match Nat.beq c 4 with
      | false => (c + 1, 0, R, mk5 (fun e => gb N e || (Nat.beq e d && gb R c && b)))
      | true => (0, 0, mk5 (fun e => gb N e || (Nat.beq e d && gb R c && b)), mk5 (fun _ => false))

def inv (x : Nat -> Bool) : Nat -> St
  | 0 => (0, 0, mk5 (Nat.beq 0), mk5 (fun _ => false))
  | k + 1 => stA (inv x k) (x k)

/-- the reachable set of layer l. -/
def Rl (x : Nat -> Bool) (l : Nat) : List Bool := mk5 (rch x l 0)

/-- the next reachable set after the rows below c and the first d bits of row c. -/
def Np (x : Nat -> Bool) (l c d : Nat) : List Bool :=
  mk5 (fun e => orN (fun c' => rch x l 0 c' && ed x l c' e) c || (ltb e d && rch x l 0 c && ed x l c e))

theorem i1 (l c d : Nat) : 25 * l + 5 * c + (d + 1) = (25 * l + 5 * c + d) + 1 := by lib_nat
theorem i2 (l c : Nat) : 25 * l + 5 * (c + 1) + 0 = (25 * l + 5 * c + 4) + 1 := by lib_nat
theorem i3 (l : Nat) : 25 * (l + 1) + 5 * 0 + 0 = (25 * l + 5 * 4 + 4) + 1 := by lib_nat


theorem s1 (A L r y y' : Bool) : ((A || (L && r && y)) || (false && r && y')) = (A || ((L || false) && r && y)) := by
  cases A <;> cases L <;> cases r <;> cases y <;> rfl
theorem s2 (A L r y : Bool) : ((A || (L && r && y)) || (true && r && y)) = (A || ((L || true) && r && y)) := by
  cases A <;> cases L <;> cases r <;> cases y <;> rfl
theorem s3 (A r y y' : Bool) : ((A || (true && r && y)) || (false && r && y')) = ((A || (r && y)) || false) := by
  cases A <;> cases r <;> cases y <;> rfl
theorem s4 (A r y : Bool) : ((A || (false && r && y)) || (true && r && y)) = ((A || (r && y)) || false) := by
  cases A <;> cases r <;> cases y <;> rfl
theorem ltb0 : forall e : Nat, ltb e 0 = false
  | 0 => rfl
  | _ + 1 => rfl

/-- one bit inside a row (d < 4). -/
theorem np_step (x : Nat -> Bool) (l c d : Nat) (hc : c < 5) :
    mk5 (fun e => gb (Np x l c d) e || (Nat.beq e d && gb (Rl x l) c && x (25 * l + 5 * c + d))) = Np x l c (d + 1) := by
  apply mk5_congr
  intro e he
  unfold Np Rl
  rw [gb5 _ e he, gb5 _ c hc, ltb_succ]
  cases hb : Nat.beq e d with
  | false => exact s1 _ _ _ _ _
  | true =>
    have hed : e = d := Nat.eq_of_beq_eq_true hb
    subst hed
    exact s2 _ _ _ _

/-- the end of a row: the next row starts with N = the rows up to c. -/
theorem np_row (x : Nat -> Bool) (l c : Nat) (hc : c < 5) :
    mk5 (fun e => gb (Np x l c 4) e || (Nat.beq e 4 && gb (Rl x l) c && x (25 * l + 5 * c + 4))) = Np x l (c + 1) 0 := by
  apply mk5_congr
  intro e he
  have h4 := ltb_four e he
  unfold Np Rl
  rw [gb5 _ e he, gb5 _ c hc, ltb0]
  cases hb : Nat.beq e 4 with
  | false =>
    rw [hb] at h4
    have hl : ltb e 4 = true := by
      cases hh : ltb e 4 with
      | false => rw [hh] at h4; exact h4
      | true => rfl
    rw [hl]
    exact s3 _ _ _ _
  | true =>
    have hed : e = 4 := Nat.eq_of_beq_eq_true hb
    subst hed
    exact s4 _ _ _

/-- inside one row: from the row start to column d. -/
theorem inv_col (x : Nat -> Bool) (l c : Nat) (hc : c < 5) (h0 : inv x (25 * l + 5 * c + 0) = (c, 0, Rl x l, Np x l c 0)) :
    forall d : Nat, d < 5 -> inv x (25 * l + 5 * c + d) = (c, d, Rl x l, Np x l c d)
  | 0, _ => h0
  | d + 1, hd => by
    rw [i1]
    show stA (inv x (25 * l + 5 * c + d)) (x (25 * l + 5 * c + d)) = _
    rw [inv_col x l c hc h0 d (Nat.lt_of_succ_lt hd)]
    show (match Nat.beq d 4 with
      | false => (c, d + 1, Rl x l, mk5 (fun e => gb (Np x l c d) e || (Nat.beq e d && gb (Rl x l) c && x (25 * l + 5 * c + d))))
      | true => _) = _
    rw [Found.Pnp3492.beq_gt d 4 (Nat.lt_of_succ_lt_succ hd), np_step x l c d hc]

/-- the row starts of one layer. -/
theorem inv_rows (x : Nat -> Bool) (l : Nat) (h0 : inv x (25 * l + 5 * 0 + 0) = (0, 0, Rl x l, Np x l 0 0)) :
    forall c : Nat, c < 5 -> inv x (25 * l + 5 * c + 0) = (c, 0, Rl x l, Np x l c 0)
  | 0, _ => h0
  | c + 1, hc => by
    rw [i2]
    show stA (inv x (25 * l + 5 * c + 4)) (x (25 * l + 5 * c + 4)) = _
    rw [inv_col x l c (Nat.lt_of_succ_lt hc) (inv_rows x l h0 c (Nat.lt_of_succ_lt hc)) 4 (Nat.lt_succ_self 4)]
    show (match Nat.beq c 4 with
      | false => (c + 1, 0, Rl x l, mk5 (fun e => gb (Np x l c 4) e || (Nat.beq e 4 && gb (Rl x l) c && x (25 * l + 5 * c + 4))))
      | true => (0, 0, mk5 (fun e => gb (Np x l c 4) e || (Nat.beq e 4 && gb (Rl x l) c && x (25 * l + 5 * c + 4))),
          mk5 (fun _ => false))) = _
    rw [Found.Pnp3492.beq_gt c 4 (Nat.lt_of_succ_lt_succ hc), np_row x l c (Nat.lt_of_succ_lt hc)]

/-- the layer starts. -/
theorem inv_layer (x : Nat -> Bool) : forall l : Nat, inv x (25 * l + 5 * 0 + 0) = (0, 0, Rl x l, Np x l 0 0)
  | 0 => by
    show (0, 0, mk5 (Nat.beq 0), mk5 (fun _ => false)) = (0, 0, Rl x 0, Np x 0 0 0)
    have e1 : mk5 (Nat.beq 0) = Rl x 0 := mk5_congr _ _ (fun e _ => rfl)
    have e2 : mk5 (fun _ => false) = Np x 0 0 0 := mk5_congr _ _ (fun e _ => by cases e <;> rfl)
    rw [e1, e2]
  | l + 1 => by
    rw [i3]
    show stA (inv x (25 * l + 5 * 4 + 4)) (x (25 * l + 5 * 4 + 4)) = _
    rw [inv_col x l 4 (Nat.lt_succ_self 4) (inv_rows x l (inv_layer x l) 4 (Nat.lt_succ_self 4)) 4 (Nat.lt_succ_self 4)]
    show (0, 0, mk5 (fun e => gb (Np x l 4 4) e || (Nat.beq e 4 && gb (Rl x l) 4 && x (25 * l + 5 * 4 + 4))),
      mk5 (fun _ => false)) = _
    rw [np_row x l 4 (Nat.lt_succ_self 4)]
    have e1 : Np x l 5 0 = Rl x (l + 1) := mk5_congr _ _ (fun e _ => by
      cases e with
      | zero => exact Found.Pnp1.or_false' _
      | succ e => exact Found.Pnp1.or_false' _)
    have e2 : mk5 (fun _ => false) = Np x (l + 1) 0 0 := mk5_congr _ _ (fun e _ => by cases e <;> rfl)
    rw [e1, e2]

/-- **the state after 25 l + 5 c + d bits.** -/
theorem inv_at (x : Nat -> Bool) (l c d : Nat) (hc : c < 5) (hd : d < 5) :
    inv x (25 * l + 5 * c + d) = (c, d, Rl x l, Np x l c d) :=
  inv_col x l c hc (inv_rows x l (inv_layer x l) c hc) d hd

theorem stp_t (B q r : Nat) (h : Nat.beq r B = true) : stp B (q, r) = (q + 1, 0) := by
  show (match Nat.beq r B with | true => (q + 1, 0) | false => (q, r + 1)) = _
  rw [h]
theorem stp_f (B q r : Nat) (h : Nat.beq r B = false) : stp B (q, r) = (q, r + 1) := by
  show (match Nat.beq r B with | true => (q + 1, 0) | false => (q, r + 1)) = _
  rw [h]

theorem f1 (B q : Nat) : (B + 1) * (q + 1) + 0 = (B + 1) * q + B + 1 := by lib_nat

theorem dm_spec (B : Nat) : forall n : Nat, (B + 1) * (dmB B n).1 + (dmB B n).2 = n /\ (dmB B n).2 <= B
  | 0 => And.intro (Nat.mul_zero (B + 1)) (Nat.zero_le B)
  | n + 1 => by
    have h := dm_spec B n
    show (B + 1) * (stp B (dmB B n)).1 + (stp B (dmB B n)).2 = n + 1 /\ (stp B (dmB B n)).2 <= B
    generalize dmB B n = p at h
    cases p with
    | mk q r =>
      have h1 : (B + 1) * q + r = n := h.1
      have h2 : r <= B := h.2
      cases hb : Nat.beq r B with
      | true =>
        have e : r = B := Nat.eq_of_beq_eq_true hb
        rw [stp_t B q r hb]
        refine And.intro ?_ (Nat.zero_le B)
        show (B + 1) * (q + 1) + 0 = n + 1
        rw [e] at h1
        rw [f1, h1]
      | false =>
        have hne : r ≠ B := fun e => by rw [e, Found.Pnp2484.beq_self] at hb; exact Bool.noConfusion hb
        rw [stp_f B q r hb]
        refine And.intro ?_ (Nat.lt_of_le_of_ne h2 hne)
        show (B + 1) * q + r + 1 = n + 1
        rw [h1]

/-- acceptance: row 0, column 0 and 0 reachable. -/
def accS (s : St) : Bool := match s with
  | (c, d, R, _) => Nat.beq c 0 && Nat.beq d 0 && gb R 0

theorem e25 (q c d : Nat) : (24 + 1) * q + ((4 + 1) * c + d) = 25 * q + 5 * c + d := by lib_nat

theorem beq_dc (c d : Nat) : Nat.beq ((4 + 1) * c + d) 0 = (Nat.beq c 0 && Nat.beq d 0) := by
  cases c <;> cases d <;> rfl

theorem c_lt (c d : Nat) (h : (4 + 1) * c + d <= 24) : c < 5 := by
  apply Nat.lt_of_not_ge
  intro hge
  have h25 : 25 <= (4 + 1) * c + d := Nat.le_trans (Nat.mul_le_mul_left (4 + 1) hge) (Nat.le_add_right _ d)
  exact Nat.not_lt_of_ge h25 (Nat.lt_succ_of_le h)

/-- **the automaton accepts exactly W5-STCONN.** -/
theorem acc_inv (z : List Bool) : accS (inv (Found.Pnp191.asg z) z.length) = W5L z := by
  have hq := dm_spec 24 z.length
  have hc := dm_spec 4 (dmB 24 z.length).2
  show accS (inv (Found.Pnp191.asg z) z.length) =
    (Nat.beq (dmB 24 z.length).2 0 && rch (Found.Pnp191.asg z) (dmB 24 z.length).1 0 0)
  generalize dmB 4 (dmB 24 z.length).2 = p2 at hc
  generalize dmB 24 z.length = p1 at hq hc
  generalize z.length = n at hq
  generalize Found.Pnp191.asg z = x
  cases p1 with
  | mk q r =>
    cases p2 with
    | mk c d =>
      have h1 : (24 + 1) * q + r = n := hq.1
      have h2 : r <= 24 := hq.2
      have h3 : (4 + 1) * c + d = r := hc.1
      have h4 : d <= 4 := hc.2
      subst h1
      subst h3
      show accS (inv x ((24 + 1) * q + ((4 + 1) * c + d))) = (Nat.beq ((4 + 1) * c + d) 0 && rch x q 0 0)
      rw [e25, inv_at x q c d (c_lt c d h2) (Nat.lt_succ_of_le h4), beq_dc]
      show (Nat.beq c 0 && Nat.beq d 0 && gb (Rl x q) 0) = _
      unfold Rl
      rw [gb5 _ 0 (Nat.zero_lt_succ 4)]

end Found.Pnp3494

#print axioms Found.Pnp3494.ltb_succ
#print axioms Found.Pnp3494.ltb_four
#print axioms Found.Pnp3494.gb5
#print axioms Found.Pnp3494.mk5_congr
#print axioms Found.Pnp3494.i1
#print axioms Found.Pnp3494.i2
#print axioms Found.Pnp3494.i3
#print axioms Found.Pnp3494.s1
#print axioms Found.Pnp3494.s2
#print axioms Found.Pnp3494.s3
#print axioms Found.Pnp3494.s4
#print axioms Found.Pnp3494.ltb0
#print axioms Found.Pnp3494.np_step
#print axioms Found.Pnp3494.np_row
#print axioms Found.Pnp3494.inv_col
#print axioms Found.Pnp3494.inv_rows
#print axioms Found.Pnp3494.inv_layer
#print axioms Found.Pnp3494.inv_at
#print axioms Found.Pnp3494.stp_t
#print axioms Found.Pnp3494.stp_f
#print axioms Found.Pnp3494.f1
#print axioms Found.Pnp3494.dm_spec
#print axioms Found.Pnp3494.e25
#print axioms Found.Pnp3494.beq_dc
#print axioms Found.Pnp3494.c_lt
#print axioms Found.Pnp3494.acc_inv
