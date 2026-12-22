/-
  T330 piece 2530. found/Pnp2530 -- W37 attack (pp), step 3: over F_2, a sum of juntas never computes AND_k.
  Walls avoided: as Pnp2526 (W53, bounded bottom fan-in; Tardos-Barrington 1998 Corollary 2 with q = 2, original
  checked). Here the degree argument becomes a parity count, with no polynomials: pc k f is the parity of the number
  of y in {0,1}^k with f y = true (y beyond k reads false). It is additive over xor (pc_xor), and it is 0 for a
  function that does not depend on some variable i < k (pc_indep: the two halves at i cancel). So the parity of
  k0 + (number of true h's), for functions h each independent of some variable below k, has pc = 0 (par_sum), while
  AND_k and its negation have pc = 1 (pc_and, pc_nand). Hence such a sum never computes AND_k or its negation
  (no_par_and). Extensionality of each h is a hypothesis (Ext), since no funext is used.
    * beqN, pc, Ext, setv, Indep, sumH, pc_congr, xor4, pc_xor, pc_const, pc_indep, par_sumH, AllInd, par_sum, and_congr,
      pc_and, pc_nand, no_par_and.
  CIC dependence: none.
-/
import found.Pnp2498
namespace Found.Pnp2530
set_option autoImplicit false
open Found.Pnp2468 (cons shx)
open Found.Pnp2496 (par par_add)

def beqN : Nat -> Nat -> Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => beqN a b

/-- Parity of the number of points of {0,1}^k where f is true. -/
def pc : Nat -> ((Nat -> Bool) -> Bool) -> Bool
  | 0, f => f (fun _ => false)
  | k + 1, f => xor (pc k (fun y => f (cons false y))) (pc k (fun y => f (cons true y)))

/-- f reads its argument pointwise. -/
def Ext (f : (Nat -> Bool) -> Bool) : Prop := forall y z : Nat -> Bool, (forall j, y j = z j) -> f y = f z

def setv (i : Nat) (b : Bool) (y : Nat -> Bool) (j : Nat) : Bool := cond (beqN j i) b (y j)

/-- f does not depend on variable i. -/
def Indep (i : Nat) (f : (Nat -> Bool) -> Bool) : Prop := forall (y : Nat -> Bool) (b : Bool), f (setv i b y) = f y

def sumH (y : Nat -> Bool) : List ((Nat -> Bool) -> Bool) -> Nat
  | [] => 0
  | h :: hs => cond (h y) (sumH y hs + 1) (sumH y hs)

theorem pc_congr : forall (k : Nat) (f g : (Nat -> Bool) -> Bool), (forall y, f y = g y) -> pc k f = pc k g
  | 0, _, _, h => h _
  | k + 1, f, g, h => by
    show xor (pc k (fun y => f (cons false y))) (pc k (fun y => f (cons true y))) =
      xor (pc k (fun y => g (cons false y))) (pc k (fun y => g (cons true y)))
    rw [pc_congr k _ _ (fun y => h (cons false y)), pc_congr k _ _ (fun y => h (cons true y))]

theorem xor4 : forall a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem pc_xor : forall (k : Nat) (f g : (Nat -> Bool) -> Bool), pc k (fun y => xor (f y) (g y)) = xor (pc k f) (pc k g)
  | 0, _, _ => rfl
  | k + 1, f, g => by
    show xor (pc k (fun y => xor (f (cons false y)) (g (cons false y))))
        (pc k (fun y => xor (f (cons true y)) (g (cons true y)))) =
      xor (xor (pc k (fun y => f (cons false y))) (pc k (fun y => f (cons true y))))
        (xor (pc k (fun y => g (cons false y))) (pc k (fun y => g (cons true y))))
    rw [pc_xor k (fun y => f (cons false y)) (fun y => g (cons false y)),
      pc_xor k (fun y => f (cons true y)) (fun y => g (cons true y)), xor4]

theorem xx : forall a : Bool, xor a a = false := by intro a; cases a <;> rfl

theorem pc_const (c : Bool) : forall k : Nat, 1 <= k -> pc k (fun _ => c) = false
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _ => xx _

theorem ext_cons (f : (Nat -> Bool) -> Bool) (hf : Ext f) (b : Bool) : Ext (fun y => f (cons b y)) := by
  intro y z h
  apply hf
  intro j
  cases j with
  | zero => rfl
  | succ j => exact h j

theorem pc_indep : forall (k i : Nat) (f : (Nat -> Bool) -> Bool), i < k -> Ext f -> Indep i f -> pc k f = false
  | 0, _, _, h, _, _ => absurd h (Nat.not_succ_le_zero _)
  | k + 1, 0, f, _, hf, hi => by
    show xor (pc k (fun y => f (cons false y))) (pc k (fun y => f (cons true y))) = false
    rw [pc_congr k (fun y => f (cons true y)) (fun y => f (cons false y)) (fun y => by
      rw [← hi (cons false y) true]
      apply hf
      intro j
      cases j with
      | zero => rfl
      | succ j => rfl)]
    exact xx _
  | k + 1, i + 1, f, h, hf, hi => by
    have hs : forall b : Bool, pc k (fun y => f (cons b y)) = false := by
      intro b
      apply pc_indep k i (fun y => f (cons b y)) (Nat.lt_of_succ_lt_succ h) (ext_cons f hf b)
      intro y c
      show f (cons b (setv i c y)) = f (cons b y)
      rw [← hi (cons b y) c]
      apply hf
      intro j
      cases j with
      | zero =>
        show b = cond (beqN 0 (i + 1)) c b
        rfl
      | succ j => rfl
    show xor (pc k (fun y => f (cons false y))) (pc k (fun y => f (cons true y))) = false
    rw [hs false, hs true]; rfl

theorem par_sumH (y : Nat -> Bool) (k0 : Nat) : forall hs : List ((Nat -> Bool) -> Bool),
    par (k0 + sumH y hs) = xor (par k0) (par (sumH y hs))
  | hs => par_add k0 (sumH y hs)

/-- Every function of the list is extensional and independent of some variable below k. -/
def AllInd (k : Nat) : List ((Nat -> Bool) -> Bool) -> Prop
  | [] => True
  | h :: hs => (Ext h /\ Exists fun i => i < k /\ Indep i h) /\ AllInd k hs

theorem pc_sumH (k : Nat) (hk : 1 <= k) : forall hs : List ((Nat -> Bool) -> Bool), AllInd k hs ->
    pc k (fun y => par (sumH y hs)) = false
  | [], _ => pc_const false k hk
  | h :: hs, ha => by
    have e : forall y, par (sumH y (h :: hs)) = xor (h y) (par (sumH y hs)) := by
      intro y
      show par (cond (h y) (sumH y hs + 1) (sumH y hs)) = _
      cases h y with
      | true => show (!(par (sumH y hs))) = xor true _; cases par (sumH y hs) <;> rfl
      | false => show par (sumH y hs) = xor false _; cases par (sumH y hs) <;> rfl
    rw [pc_congr k _ _ e, pc_xor, pc_sumH k hk hs ha.2]
    have ⟨hext, i, hi, hind⟩ := ha.1
    rw [pc_indep k i h hi hext hind]; rfl

/-- **A constant plus a sum of juntas has pc = 0.** -/
theorem par_sum (k : Nat) (hk : 1 <= k) (k0 : Nat) (hs : List ((Nat -> Bool) -> Bool)) (ha : AllInd k hs) :
    pc k (fun y => par (k0 + sumH y hs)) = false := by
  rw [pc_congr k _ _ (fun y => par_sumH y k0 hs), pc_xor, pc_const (par k0) k hk, pc_sumH k hk hs ha]; rfl

theorem and_congr : forall (k : Nat) (y z : Nat -> Bool), (forall j, y j = z j) ->
    Found.Pnp2468.andB k y = Found.Pnp2468.andB k z
  | 0, _, _, _ => rfl
  | k + 1, y, z, h => by
    show (y 0 && Found.Pnp2468.andB k (shx y)) = (z 0 && Found.Pnp2468.andB k (shx z))
    rw [h 0, and_congr k (shx y) (shx z) (fun j => h (j + 1))]

theorem pc_and : forall k : Nat, pc k (Found.Pnp2468.andB k) = true
  | 0 => rfl
  | k + 1 => by
    show xor (pc k (fun y => (false && Found.Pnp2468.andB k (shx (cons false y)))))
      (pc k (fun y => (true && Found.Pnp2468.andB k (shx (cons true y))))) = true
    have e1 : pc k (fun y => (false && Found.Pnp2468.andB k (shx (cons false y)))) = pc k (fun _ => false) := rfl
    have e2 : pc k (fun y => (true && Found.Pnp2468.andB k (shx (cons true y)))) = pc k (Found.Pnp2468.andB k) :=
      pc_congr k _ _ (fun y => and_congr k _ _ (fun _ => rfl))
    rw [e1, e2, pc_and k]
    cases k with
    | zero => rfl
    | succ k => rw [pc_const false (k + 1) (Nat.succ_pos k)]; rfl

theorem pc_nand (k : Nat) (hk : 1 <= k) : pc k (fun y => !(Found.Pnp2468.andB k y)) = true := by
  have e : forall y, (!(Found.Pnp2468.andB k y)) = xor true (Found.Pnp2468.andB k y) := by
    intro y; cases Found.Pnp2468.andB k y <;> rfl
  rw [pc_congr k _ _ e, pc_xor, pc_const true k hk, pc_and]; rfl

/-- **Over F_2 a constant plus a sum of juntas on fewer than all k variables is neither AND_k nor its negation.** -/
theorem no_par_and (k : Nat) (hk : 1 <= k) (k0 : Nat) (hs : List ((Nat -> Bool) -> Bool)) (ha : AllInd k hs)
    (neg : Bool) (h : forall y, par (k0 + sumH y hs) = xor neg (Found.Pnp2468.andB k y)) : False := by
  have t := par_sum k hk k0 hs ha
  rw [pc_congr k _ _ h] at t
  cases neg with
  | false =>
    have e : pc k (fun y => xor false (Found.Pnp2468.andB k y)) = pc k (Found.Pnp2468.andB k) :=
      pc_congr k _ _ (fun y => by cases Found.Pnp2468.andB k y <;> rfl)
    rw [e, pc_and] at t; exact Bool.noConfusion t
  | true =>
    have e : pc k (fun y => xor true (Found.Pnp2468.andB k y)) = pc k (fun y => !(Found.Pnp2468.andB k y)) :=
      pc_congr k _ _ (fun y => by cases Found.Pnp2468.andB k y <;> rfl)
    rw [e, pc_nand k hk] at t; exact Bool.noConfusion t

end Found.Pnp2530

#print axioms Found.Pnp2530.pc_congr
#print axioms Found.Pnp2530.xor4
#print axioms Found.Pnp2530.pc_xor
#print axioms Found.Pnp2530.xx
#print axioms Found.Pnp2530.pc_const
#print axioms Found.Pnp2530.ext_cons
#print axioms Found.Pnp2530.pc_indep
#print axioms Found.Pnp2530.par_sumH
#print axioms Found.Pnp2530.pc_sumH
#print axioms Found.Pnp2530.par_sum
#print axioms Found.Pnp2530.and_congr
#print axioms Found.Pnp2530.pc_and
#print axioms Found.Pnp2530.pc_nand
#print axioms Found.Pnp2530.no_par_and
