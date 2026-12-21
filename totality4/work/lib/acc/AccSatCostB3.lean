/-
  lib/acc/AccSatCostB3.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  third piece of the counted build (AccSatCostB): the seed list of one prime, seedF e B t q = mapL g (tupL (prodL els els) t)
  (AccSeedD), counted with the per-tuple cost of g (the field vectors vecsT) left as a parameter C.
    prodPC, prodP_val, prodP_cnt   pairs prodL xs ys with count 2·|xs|·|ys|
    mapC, map_val, map_le          mapL g with per-element costs c a ≤ C: count ≤ |l|·(C + 1)
    len_tup, len_prodP             |tupL L t| = |L|^t, |prodL xs ys| = |xs|·|ys|
    seed_le                        pairs + tuples + map: count ≤ 2m^2 + 2(t+1)(m·m)^t + (m·m)^t·(C+1), m = |els| ≥ 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB2

namespace LibAccSatCostB3
open LibAccSmallBias LibAccFqRounds LibAccProdBad LibAccSatCostB2

variable {A B : Type}

/-- prodL with its count. -/
def prodPC (xs : List A) (ys : List B) : List (A × B) × Nat :=
  (prodL xs ys, 2 * (cntL xs * cntL ys))

theorem prodP_val (xs : List A) (ys : List B) : (prodPC xs ys).1 = prodL xs ys := rfl
theorem prodP_cnt (xs : List A) (ys : List B) : (prodPC xs ys).2 = 2 * (cntL xs * cntL ys) := rfl

/-- mapL with a cost per element (+ 1 per written cell). -/
def mapC (g : A → B) (c : A → Nat) : List A → List B × Nat
  | [] => ([], 0)
  | a :: l => (g a :: (mapC g c l).1, (mapC g c l).2 + (c a + 1))

theorem map_val (g : A → B) (c : A → Nat) : ∀ l, (mapC g c l).1 = mapL g l
  | [] => rfl
  | a :: l => by show g a :: (mapC g c l).1 = g a :: mapL g l; rw [map_val g c l]

theorem map_le (g : A → B) (c : A → Nat) (C : Nat) (hc : ∀ a, c a ≤ C) : ∀ l, (mapC g c l).2 ≤ cntL l * (C + 1)
  | [] => Nat.zero_le _
  | a :: l => by
    show (mapC g c l).2 + (c a + 1) ≤ (1 + sumS (fun _ => 1) l) * (C + 1)
    refine Nat.le_trans (Nat.add_le_add (map_le g c C hc l) (Nat.succ_le_succ (hc a))) (Nat.le_of_eq ?_)
    show cntL l * (C + 1) + (C + 1) = (1 + cntL l) * (C + 1)
    generalize cntL l = u
    lib_nat

theorem len_tup (L : List A) : ∀ t, cntL (tupL L t) = cntL L ^ t
  | 0 => rfl
  | t + 1 => by
    show sumS (fun _ => 1) (bindL (fun a => mapL (fun τ => a :: τ) (tupL L t)) L) = cntL L ^ t * cntL L
    rw [sumS_bind]
    have e : ∀ a : A, sumS (fun _ => 1) (mapL (fun τ => a :: τ) (tupL L t)) = 1 * cntL L ^ t := fun a => by
      rw [sumS_map]; show cntL (tupL L t) = _; rw [len_tup L t, Nat.one_mul]
    rw [sumS_congr e, sumS_mul]
    exact Nat.mul_comm _ _

theorem len_prodP (xs : List A) (ys : List B) : cntL (prodL xs ys) = cntL xs * cntL ys := by
  show sumS (fun _ => 1) (bindL (fun x => mapL (fun y => (x, y)) ys) xs) = cntL xs * cntL ys
  rw [sumS_bind]
  have e : ∀ x : A, sumS (fun _ => 1) (mapL (fun y => (x, y)) ys) = 1 * cntL ys := fun x => by
    rw [sumS_map]; exact (Nat.one_mul _).symm
  rw [sumS_congr e, sumS_mul]; rfl

/-- **The counted seed list of one prime.** -/
theorem seed_le (els : List A) (hm : 1 ≤ cntL els) (t : Nat) (g : List (A × A) → B) (c : List (A × A) → Nat) (C : Nat)
    (hc : ∀ a, c a ≤ C) :
    (prodPC els els).2 + (tupC (prodPC els els).1 t).2 + (mapC g c (tupC (prodPC els els).1 t).1).2 ≤
      2 * (cntL els * cntL els) + 2 * (t + 1) * (cntL els * cntL els) ^ t + (cntL els * cntL els) ^ t * (C + 1) := by
  have hp : cntL (prodL els els) = cntL els * cntL els := len_prodP els els
  have h1 : 1 ≤ cntL (prodL els els) := by
    rw [hp]; exact Nat.le_trans hm (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hm))
  have h2 := tup_le (prodL els els) h1 t
  have h3 := map_le g c C hc (tupC (prodL els els) t).1
  have h4 : cntL (tupC (prodL els els) t).1 = (cntL els * cntL els) ^ t := by rw [tup_val, len_tup, hp]
  rw [hp] at h2
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) h2)
    (Nat.le_trans h3 (Nat.le_of_eq (congrArg (fun z => z * (C + 1)) h4)))

end LibAccSatCostB3

#print axioms LibAccSatCostB3.prodP_val
#print axioms LibAccSatCostB3.prodP_cnt
#print axioms LibAccSatCostB3.map_val
#print axioms LibAccSatCostB3.map_le
#print axioms LibAccSatCostB3.len_tup
#print axioms LibAccSatCostB3.len_prodP
#print axioms LibAccSatCostB3.seed_le
