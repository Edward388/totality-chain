/-
  lib/acc/AccSatCostB22.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  twenty-second piece of the counted build (AccSatCostB): the counted primitives of the field build (AccFieldStepD,
  AccFieldTowerD), with a cost mu per field multiplication and al per addition (the field arithmetic costs are bounded
  in later pieces):
    pwC, pwC_val, pwC_cnt         c^n by repeated multiplication: n·mu
    trcC, trcC_val, trcC_cnt      the trace sum: e·(al + p·mu)  (p = p1 + 1)
    findLC, findLC_val, findLC_le first element with P: ≤ |l|·(C + 1) when every test costs ≤ C
    findDC, findDC_val, findDC_cnt   the bounded search of AccFactorD: 3·N; lpkC: least prime factor test, 3·m
    prodC2, allTPC, allTPC_val, allTPC_cnt   all tuples (KumUnits.allTP): cells written = Σ sizes
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB21

namespace LibAccSatCostB22
open DetChain LibRing

section Pow
variable {R : Type} (K : CRing R) (mu al : Nat)

def pwC (a : R) : Nat → R × Nat
  | 0 => (K.one, 0)
  | n + 1 => (K.mul (pwC a n).1 a, (pwC a n).2 + mu)

theorem pwC_val (a : R) : ∀ n, (pwC K mu a n).1 = pw K a n
  | 0 => rfl
  | n + 1 => by show K.mul (pwC K mu a n).1 a = K.mul (pw K a n) a; rw [pwC_val a n]

theorem pwC_cnt (a : R) : ∀ n, (pwC K mu a n).2 = n * mu
  | 0 => (Nat.zero_mul mu).symm
  | n + 1 => by show (pwC K mu a n).2 + mu = (n + 1) * mu; rw [pwC_cnt a n, Nat.succ_mul]

def trcC (p1 : Nat) (c : R) : Nat → R × Nat
  | 0 => (K.zero, 0)
  | e + 1 => (K.add c (pwC K mu (trcC p1 c e).1 (p1 + 1)).1, (trcC p1 c e).2 + (al + (pwC K mu (trcC p1 c e).1 (p1 + 1)).2))

theorem trcC_val (p1 : Nat) (c : R) : ∀ e, (trcC K mu al p1 c e).1 = LibASFrob.trc K p1 c e
  | 0 => rfl
  | e + 1 => by
    show K.add c (pwC K mu (trcC K mu al p1 c e).1 (p1 + 1)).1 = K.add c (pw K (LibASFrob.trc K p1 c e) (p1 + 1))
    rw [pwC_val, trcC_val p1 c e]

theorem trcC_cnt (p1 : Nat) (c : R) : ∀ e, (trcC K mu al p1 c e).2 = e * (al + (p1 + 1) * mu)
  | 0 => (Nat.zero_mul _).symm
  | e + 1 => by
    show (trcC K mu al p1 c e).2 + (al + (pwC K mu _ (p1 + 1)).2) = (e + 1) * (al + (p1 + 1) * mu)
    rw [trcC_cnt p1 c e, pwC_cnt]; exact (Nat.succ_mul e _).symm

end Pow

section Find
variable {R : Type}

/-- findL with the cost of each test. -/
def findLC (P : R → Bool) (cP : R → Nat) (d : R) : List R → R × Nat
  | [] => (d, 0)
  | a :: l => match P a with
    | true => (a, cP a + 1)
    | false => ((findLC P cP d l).1, cP a + 1 + (findLC P cP d l).2)

theorem findLC_val (P : R → Bool) (cP : R → Nat) (d : R) : ∀ l, (findLC P cP d l).1 = LibAccFieldStepD.findL P d l
  | [] => rfl
  | a :: l => by
    unfold findLC LibAccFieldStepD.findL
    cases P a with
    | true => rfl
    | false => exact findLC_val P cP d l

theorem findLC_le (P : R → Bool) (cP : R → Nat) (d : R) (C : Nat) (hC : ∀ a, cP a ≤ C) :
    ∀ l : List R, (findLC P cP d l).2 ≤ l.length * (C + 1)
  | [] => Nat.zero_le _
  | a :: l => by
    unfold findLC
    cases P a with
    | true =>
      show cP a + 1 ≤ (l.length + 1) * (C + 1)
      rw [Nat.succ_mul]; exact Nat.le_trans (Nat.succ_le_succ (hC a)) (Nat.le_add_left _ _)
    | false =>
      show cP a + 1 + (findLC P cP d l).2 ≤ (l.length + 1) * (C + 1)
      rw [Nat.succ_mul, Nat.add_comm (l.length * (C + 1))]
      exact Nat.add_le_add (Nat.succ_le_succ (hC a)) (findLC_le P cP d C hC l)

end Find

section Search
variable (P : Nat → Bool)

/-- the bounded search findD, counted: one comparison, one test, one write per step. -/
def findDC : Nat → Nat × Nat
  | 0 => (0, 0)
  | N + 1 => (match Nat.blt (findDC N).1 N with
      | true => (findDC N).1
      | false => match P N with
        | true => N
        | false => N + 1, (findDC N).2 + 3)

theorem findDC_val : ∀ N, (findDC P N).1 = LibAccFactorD.findD P N
  | 0 => rfl
  | N + 1 => by
    show (match Nat.blt (findDC P N).1 N with
      | true => (findDC P N).1
      | false => match P N with
        | true => N
        | false => N + 1) = _
    rw [findDC_val N]; rfl

theorem findDC_cnt : ∀ N, (findDC P N).2 = 3 * N
  | 0 => rfl
  | N + 1 => by show (findDC P N).2 + 3 = 3 * (N + 1); rw [findDC_cnt N]; rfl

end Search

/-- the least-prime-factor search, counted. -/
def lpkC (m : Nat) : Nat × Nat := findDC (fun k => Nat.beq (LibMod.md (k + 2) m) 0) m

theorem lpkC_val (m : Nat) : (lpkC m).1 = LibAccFactorD.lpk m := findDC_val _ m
theorem lpkC_cnt (m : Nat) : (lpkC m).2 = 3 * m := findDC_cnt _ m

section Tup
variable {A B : Type}

def pairsC (a : A) (m : List B) : List (A × B) × Nat := (LibKumUnits.pairs a m, LibKumUnits.len m)

def prodC2 : List A → List B → List (A × B) × Nat
  | [], _ => ([], 0)
  | a :: l, m => (LibKumUnits.app (pairsC a m).1 (prodC2 l m).1, (pairsC a m).2 + (prodC2 l m).2)

theorem prodC2_val (m : List B) : ∀ l : List A, (prodC2 l m).1 = LibKumUnits.prodL l m
  | [] => rfl
  | a :: l => by
    show LibKumUnits.app (LibKumUnits.pairs a m) (prodC2 l m).1 = LibKumUnits.app (LibKumUnits.pairs a m) (LibKumUnits.prodL l m)
    rw [prodC2_val m l]

theorem prodC2_cnt (m : List B) : ∀ l : List A, (prodC2 l m).2 = LibKumUnits.len l * LibKumUnits.len m
  | [] => (Nat.zero_mul _).symm
  | a :: l => by
    show LibKumUnits.len m + (prodC2 l m).2 = (LibKumUnits.len l + 1) * LibKumUnits.len m
    rw [prodC2_cnt m l, Nat.succ_mul, Nat.add_comm]

end Tup

section AllTP
variable {R : Type}

/-- all tuples, counted (the cells of every product written). -/
def allTPC (els : List R) : (N : Nat) → List (LibTPoly.TP R N) × Nat
  | 0 => (els, 0)
  | N + 1 => ((prodC2 els (allTPC els N).1).1, (allTPC els N).2 + (prodC2 els (allTPC els N).1).2)

theorem allTPC_val (els : List R) : ∀ N, (allTPC els N).1 = LibKumUnits.allTP els N
  | 0 => rfl
  | N + 1 => by
    show (prodC2 els (allTPC els N).1).1 = LibKumUnits.prodL els (LibKumUnits.allTP els N)
    rw [prodC2_val, allTPC_val els N]

end AllTP

end LibAccSatCostB22

#print axioms LibAccSatCostB22.pwC_val
#print axioms LibAccSatCostB22.pwC_cnt
#print axioms LibAccSatCostB22.trcC_val
#print axioms LibAccSatCostB22.trcC_cnt
#print axioms LibAccSatCostB22.findLC_val
#print axioms LibAccSatCostB22.findLC_le
#print axioms LibAccSatCostB22.findDC_val
#print axioms LibAccSatCostB22.findDC_cnt
#print axioms LibAccSatCostB22.lpkC_val
#print axioms LibAccSatCostB22.lpkC_cnt
#print axioms LibAccSatCostB22.prodC2_val
#print axioms LibAccSatCostB22.prodC2_cnt
#print axioms LibAccSatCostB22.allTPC_val
