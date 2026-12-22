/-
  T330 piece 2491. found/Pnp2491 -- W37 tool (bb), step 1: the F_2 algebraic normal form measure; OR has full support.
  Walls avoided: W48 (the F_3 measure makes a MOD_2 gate of fan-in K cost (1 + S^2)^K; over F_2 a MOD_2 gate of any
  fan-in only adds supports), W46 (exact; no approximation).
  BT n is the truth table of an n-bit Boolean function (first variable splits the table), mobius the F_2 Moebius
  transform: (a, b) |-> (M a, M a xor M b). It is linear (mob_xor); the table of the monomial prod_{S i} x_i goes to the
  point table of S (mob_mono). A function given as a XOR of B monomials has a transform with at most B true entries
  (mob_anf), while OR of n bits has transform 'all ones except the empty set' (mob_or), with 2^n - 1 true entries. So
  an F_2 polynomial for OR_n has at least 2^n - 1 monomials (anf_or).
    * BT, cons, sh, tabB, tabB_congr, txor, tabB_xor, mob, txor_comm, txor_assoc, txor4, mob_xor, zeroT, oneT, delta, mob_zero, txor_self, txor_zero, zero_txor,
      mono, tab_false, mob_mono, anf, mob_anf, nzB, nz_xor, nz_zero, nz_delta, orB, E, tab_true, mob_one, mob_or, nz_one, nz_or,
      anf_or.
  CIC dependence: none.
-/
import found.Pnp2466
import lib.Semi
namespace Found.Pnp2491
set_option autoImplicit false

def BT : Nat -> Type
  | 0 => Bool
  | n + 1 => Prod (BT n) (BT n)

def cons (b : Bool) (y : Nat -> Bool) : Nat -> Bool
  | 0 => b
  | i + 1 => y i

def sh (S : Nat -> Bool) (i : Nat) : Bool := S (i + 1)

def tabB : (n : Nat) -> ((Nat -> Bool) -> Bool) -> BT n
  | 0, f => f (fun _ => false)
  | n + 1, f => (tabB n (fun y => f (cons false y)), tabB n (fun y => f (cons true y)))

theorem tabB_congr : forall (n : Nat) (f g : (Nat -> Bool) -> Bool), (forall x, f x = g x) -> tabB n f = tabB n g
  | 0, _, _, h => h _
  | n + 1, f, g, h => by
    show (tabB n (fun y => f (cons false y)), tabB n (fun y => f (cons true y))) =
      (tabB n (fun y => g (cons false y)), tabB n (fun y => g (cons true y)))
    rw [tabB_congr n _ _ (fun y => h (cons false y)), tabB_congr n _ _ (fun y => h (cons true y))]

def txor : (n : Nat) -> BT n -> BT n -> BT n
  | 0, a, b => xor a b
  | n + 1, a, b => (txor n a.1 b.1, txor n a.2 b.2)

theorem tabB_xor : forall (n : Nat) (f g : (Nat -> Bool) -> Bool),
    tabB n (fun x => xor (f x) (g x)) = txor n (tabB n f) (tabB n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show (tabB n (fun y => xor (f (cons false y)) (g (cons false y))), tabB n (fun y => xor (f (cons true y)) (g (cons true y)))) =
      (txor n (tabB n _) (tabB n _), txor n (tabB n _) (tabB n _))
    rw [tabB_xor n (fun y => f (cons false y)) (fun y => g (cons false y)),
      tabB_xor n (fun y => f (cons true y)) (fun y => g (cons true y))]

/-- The F_2 Moebius transform. -/
def mob : (n : Nat) -> BT n -> BT n
  | 0, a => a
  | n + 1, a => (mob n a.1, txor n (mob n a.1) (mob n a.2))

theorem txor_comm : forall (n : Nat) (a b : BT n), txor n a b = txor n b a
  | 0, a, b => by
    show xor a b = xor b a
    cases a <;> cases b <;> rfl
  | n + 1, a, b => by
    show (txor n a.1 b.1, txor n a.2 b.2) = (txor n b.1 a.1, txor n b.2 a.2)
    rw [txor_comm n a.1 b.1, txor_comm n a.2 b.2]

theorem txor_assoc : forall (n : Nat) (a b c : BT n), txor n (txor n a b) c = txor n a (txor n b c)
  | 0, a, b, c => by
    show xor (xor a b) c = xor a (xor b c)
    cases a <;> cases b <;> cases c <;> rfl
  | n + 1, a, b, c => by
    show (txor n (txor n a.1 b.1) c.1, txor n (txor n a.2 b.2) c.2) = (txor n a.1 (txor n b.1 c.1), txor n a.2 (txor n b.2 c.2))
    rw [txor_assoc n a.1 b.1 c.1, txor_assoc n a.2 b.2 c.2]

theorem txor4 (n : Nat) (a b c d : BT n) : txor n (txor n a b) (txor n c d) = txor n (txor n a c) (txor n b d) := by
  rw [txor_assoc, txor_assoc, ← txor_assoc n b c d, txor_comm n b c, txor_assoc n c b d]

theorem mob_xor : forall (n : Nat) (a b : BT n), mob n (txor n a b) = txor n (mob n a) (mob n b)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    show (mob n (txor n a.1 b.1), txor n (mob n (txor n a.1 b.1)) (mob n (txor n a.2 b.2))) =
      (txor n (mob n a.1) (mob n b.1), txor n (txor n (mob n a.1) (mob n a.2)) (txor n (mob n b.1) (mob n b.2)))
    rw [mob_xor n a.1 b.1, mob_xor n a.2 b.2, txor4]

def zeroT : (n : Nat) -> BT n
  | 0 => false
  | n + 1 => (zeroT n, zeroT n)

def oneT : (n : Nat) -> BT n
  | 0 => true
  | n + 1 => (oneT n, oneT n)

/-- The point table of a subset S of the first n variables. -/
def delta : (n : Nat) -> (Nat -> Bool) -> BT n
  | 0, _ => true
  | n + 1, S => cond (S 0) (zeroT n, delta n (sh S)) (delta n (sh S), zeroT n)

theorem mob_zero : forall n : Nat, mob n (zeroT n) = zeroT n
  | 0 => rfl
  | n + 1 => by
    show (mob n (zeroT n), txor n (mob n (zeroT n)) (mob n (zeroT n))) = (zeroT n, zeroT n)
    rw [mob_zero n]
    exact congrArg _ (txor_self n (zeroT n))
  where txor_self : forall (n : Nat) (a : BT n), txor n a a = zeroT n
    | 0, a => by show xor a a = false; cases a <;> rfl
    | n + 1, a => by
      show (txor n a.1 a.1, txor n a.2 a.2) = (zeroT n, zeroT n)
      rw [txor_self n a.1, txor_self n a.2]

theorem txor_self : forall (n : Nat) (a : BT n), txor n a a = zeroT n := mob_zero.txor_self

theorem txor_zero : forall (n : Nat) (a : BT n), txor n a (zeroT n) = a
  | 0, a => by show xor a false = a; cases a <;> rfl
  | n + 1, (a1, a2) => by
    show (txor n a1 (zeroT n), txor n a2 (zeroT n)) = (a1, a2)
    rw [txor_zero n a1, txor_zero n a2]

theorem zero_txor (n : Nat) (a : BT n) : txor n (zeroT n) a = a := by rw [txor_comm, txor_zero]

/-- The monomial of S. -/
def mono : Nat -> (Nat -> Bool) -> (Nat -> Bool) -> Bool
  | 0, _, _ => true
  | n + 1, S, x => (!(S 0) || x 0) && mono n (sh S) (fun i => x (i + 1))

theorem tab_false : forall n : Nat, tabB n (fun _ => false) = zeroT n
  | 0 => rfl
  | n + 1 => by
    show (tabB n (fun _ => false), tabB n (fun _ => false)) = (zeroT n, zeroT n)
    rw [tab_false n]

theorem mob_mono : forall (n : Nat) (S : Nat -> Bool), mob n (tabB n (mono n S)) = delta n S
  | 0, _ => rfl
  | n + 1, S => by
    have h0 : tabB n (fun y => mono (n + 1) S (cons false y)) = cond (S 0) (zeroT n) (tabB n (mono n (sh S))) := by
      cases e : S 0
      · exact tabB_congr n _ _ (fun y => by show ((!(S 0) || false) && mono n (sh S) y) = _; rw [e]; rfl)
      · show tabB n (fun y => mono (n + 1) S (cons false y)) = zeroT n
        rw [← tab_false n]
        exact tabB_congr n _ _ (fun y => by show ((!(S 0) || false) && mono n (sh S) y) = false; rw [e]; rfl)
    have h1 : tabB n (fun y => mono (n + 1) S (cons true y)) = tabB n (mono n (sh S)) :=
      tabB_congr n _ _ (fun y => by show ((!(S 0) || true) && mono n (sh S) y) = _; cases S 0 <;> rfl)
    show (mob n (tabB n (fun y => mono (n + 1) S (cons false y))),
      txor n (mob n (tabB n (fun y => mono (n + 1) S (cons false y)))) (mob n (tabB n (fun y => mono (n + 1) S (cons true y))))) =
      cond (S 0) (zeroT n, delta n (sh S)) (delta n (sh S), zeroT n)
    rw [h0, h1, mob_mono n (sh S)]
    cases S 0
    · show (mob n (tabB n (mono n (sh S))), txor n (mob n (tabB n (mono n (sh S)))) (delta n (sh S))) = (delta n (sh S), zeroT n)
      rw [mob_mono n (sh S), txor_self]
    · show (mob n (zeroT n), txor n (mob n (zeroT n)) (delta n (sh S))) = (zeroT n, delta n (sh S))
      rw [mob_zero, zero_txor]

/-- XOR of the monomials in a list. -/
def anf (n : Nat) : List (Nat -> Bool) -> (Nat -> Bool) -> Bool
  | [], _ => false
  | S :: L, x => xor (mono n S x) (anf n L x)

def nzB : (n : Nat) -> BT n -> Nat
  | 0, a => cond a 1 0
  | n + 1, a => nzB n a.1 + nzB n a.2

theorem nz_xor : forall (n : Nat) (a b : BT n), nzB n (txor n a b) <= nzB n a + nzB n b
  | 0, a, b => by
    show cond (xor a b) 1 0 <= cond a 1 0 + cond b 1 0
    cases a <;> cases b <;> exact Nat.le_of_ble_eq_true rfl
  | n + 1, a, b => by
    show nzB n (txor n a.1 b.1) + nzB n (txor n a.2 b.2) <= nzB n a.1 + nzB n a.2 + (nzB n b.1 + nzB n b.2)
    have e : nzB n a.1 + nzB n a.2 + (nzB n b.1 + nzB n b.2) = (nzB n a.1 + nzB n b.1) + (nzB n a.2 + nzB n b.2) := by
      generalize nzB n a.1 = p; generalize nzB n a.2 = q; generalize nzB n b.1 = r; generalize nzB n b.2 = s; lib_nat
    rw [e]
    exact Nat.add_le_add (nz_xor n a.1 b.1) (nz_xor n a.2 b.2)

theorem nz_zero : forall n : Nat, nzB n (zeroT n) = 0
  | 0 => rfl
  | n + 1 => by show nzB n (zeroT n) + nzB n (zeroT n) = 0; rw [nz_zero n]

theorem nz_delta : forall (n : Nat) (S : Nat -> Bool), nzB n (delta n S) = 1
  | 0, _ => rfl
  | n + 1, S => by
    show nzB (n + 1) (cond (S 0) (zeroT n, delta n (sh S)) (delta n (sh S), zeroT n)) = 1
    cases S 0
    · show nzB n (delta n (sh S)) + nzB n (zeroT n) = 1; rw [nz_delta n, nz_zero]
    · show nzB n (zeroT n) + nzB n (delta n (sh S)) = 1; rw [nz_delta n, nz_zero]

/-- **An XOR of B monomials has at most B Moebius coefficients.** -/
theorem mob_anf (n : Nat) : forall L : List (Nat -> Bool), nzB n (mob n (tabB n (anf n L))) <= L.length
  | [] => by
    have z : tabB n (anf n []) = zeroT n := tab_false n
    rw [z, mob_zero, nz_zero]; exact Nat.le_refl 0
  | S :: L => by
    have e : tabB n (anf n (S :: L)) = txor n (tabB n (mono n S)) (tabB n (anf n L)) := tabB_xor n _ _
    rw [e, mob_xor, mob_mono]
    apply Nat.le_trans (nz_xor n _ _)
    rw [nz_delta, Nat.add_comm 1]
    exact Nat.succ_le_succ (mob_anf n L)

def orB : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => false
  | n + 1, x => x 0 || orB n (fun i => x (i + 1))

def E : Nat -> Bool := fun _ => false

theorem tab_true : forall n : Nat, tabB n (fun _ => true) = oneT n
  | 0 => rfl
  | n + 1 => by
    show (tabB n (fun _ => true), tabB n (fun _ => true)) = (oneT n, oneT n)
    rw [tab_true n]

theorem mob_one (n : Nat) : mob n (oneT n) = delta n E := by
  have h : tabB n (mono n E) = oneT n := by
    rw [← tab_true n]
    exact tabB_congr n _ _ (fun x => mono_E n x)
  rw [← h, mob_mono]
  where mono_E : forall (n : Nat) (x : Nat -> Bool), mono n E x = true
    | 0, _ => rfl
    | n + 1, x => by show ((!false || x 0) && mono n (sh E) (fun i => x (i + 1))) = true; exact mono_E n _

/-- **The Moebius transform of OR is all ones except at the empty set.** -/
theorem mob_or : forall n : Nat, mob n (tabB n (orB n)) = txor n (oneT n) (delta n E)
  | 0 => rfl
  | n + 1 => by
    have h0 : tabB n (fun y => orB (n + 1) (cons false y)) = tabB n (orB n) := tabB_congr n _ _ (fun y => rfl)
    have h1 : tabB n (fun y => orB (n + 1) (cons true y)) = oneT n := by
      rw [← tab_true n]; exact tabB_congr n _ _ (fun y => rfl)
    show (mob n (tabB n (fun y => orB (n + 1) (cons false y))),
      txor n (mob n (tabB n (fun y => orB (n + 1) (cons false y)))) (mob n (tabB n (fun y => orB (n + 1) (cons true y))))) =
      (txor n (oneT n) (delta n (sh E)), txor n (oneT n) (zeroT n))
    rw [h0, h1, mob_or n, mob_one, txor_zero, txor_assoc, txor_self, txor_zero]
    rfl

theorem nz_one : forall n : Nat, nzB n (oneT n) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show nzB n (oneT n) + nzB n (oneT n) = 2 ^ n * 2
    rw [nz_one n]; generalize 2 ^ n = a; lib_nat

theorem nz_or : forall n : Nat, nzB n (txor n (oneT n) (delta n E)) + 1 = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show nzB n (txor n (oneT n) (delta n (sh E))) + nzB n (txor n (oneT n) (zeroT n)) + 1 = 2 ^ n * 2
    rw [txor_zero, nz_one]
    have h := nz_or n
    have e : sh E = E := rfl
    rw [e]
    generalize nzB n (txor n (oneT n) (delta n E)) = a at h
    rw [← h]; lib_nat

/-- **An F_2 polynomial for OR of n bits has at least 2^n - 1 monomials.** -/
theorem anf_or (n : Nat) (L : List (Nat -> Bool)) (h : forall x, orB n x = anf n L x) : 2 ^ n <= L.length + 1 := by
  have e : tabB n (orB n) = tabB n (anf n L) := tabB_congr n _ _ h
  have b := mob_anf n L
  rw [← e, mob_or] at b
  rw [← nz_or n]
  exact Nat.succ_le_succ b

end Found.Pnp2491

#print axioms Found.Pnp2491.tabB_congr
#print axioms Found.Pnp2491.tabB_xor
#print axioms Found.Pnp2491.txor_comm
#print axioms Found.Pnp2491.txor_assoc
#print axioms Found.Pnp2491.txor4
#print axioms Found.Pnp2491.mob_xor
#print axioms Found.Pnp2491.mob_zero
#print axioms Found.Pnp2491.txor_self
#print axioms Found.Pnp2491.txor_zero
#print axioms Found.Pnp2491.zero_txor
#print axioms Found.Pnp2491.tab_false
#print axioms Found.Pnp2491.mob_mono
#print axioms Found.Pnp2491.nz_xor
#print axioms Found.Pnp2491.nz_zero
#print axioms Found.Pnp2491.nz_delta
#print axioms Found.Pnp2491.mob_anf
#print axioms Found.Pnp2491.tab_true
#print axioms Found.Pnp2491.mob_one
#print axioms Found.Pnp2491.mob_or
#print axioms Found.Pnp2491.nz_one
#print axioms Found.Pnp2491.nz_or
#print axioms Found.Pnp2491.anf_or
