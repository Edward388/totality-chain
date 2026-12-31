/-
  lib/acc/AccFlatGate.lean — T46 shared library (P vs NP cell 5' round 1707, wires-to-gates reduction step).
  A gate of the exact-sum layered model (LibAccW5SplitG.layG: gate i applies h i to sum_{t<R} w i t * v t) whose
  support meets the free set in at most one input u depends, once every non-free input is fixed, only on v u
  (flat_gate). With the supports of a layer (supL) fed to the greedy free set of LibAccSmallLayer, every gate of the
  layer has at most one free input in its support (flat_layer), so all of its small gates become literals or constants.
    sup, supL, memF_sup, flat_gate, memB, mem_of_memB, flat_layer
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSmallLayer
import lib.acc.AccW5SplitG

namespace LibAccFlatGate
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW5SplitG (layG)
open LibAccSmallLayer (MemF MemL anyL anyL_wit chosenL indep and_true')

/-- **a gate seeing at most one free input** is a function of that input once the rest is fixed. -/
theorem flat_gate (R : Nat) (w h : Nat → Nat → Nat) (i u : Nat) (fr : Nat → Bool) (v v' : Nat → Nat)
    (hone : ∀ t, t < R → w i t ≠ 0 → fr t = true → t = u)
    (hoff : ∀ t, t < R → fr t = false → v t = v' t) (hu : v u = v' u) :
    layG R w h v i = layG R w h v' i := by
  show h i (gsum (fun t => w i t * v t) R) = h i (gsum (fun t => w i t * v' t) R)
  rw [gsum_congr (fun t => w i t * v t) (fun t => w i t * v' t) R (fun t ht => ?_)]
  cases Nat.decEq (w i t) 0 with
  | isTrue h0 => show w i t * v t = w i t * v' t; rw [h0, Nat.zero_mul, Nat.zero_mul]
  | isFalse h0 =>
    show w i t * v t = w i t * v' t
    cases e : fr t with
    | true => rw [hone t ht h0 e, hu]
    | false => rw [hoff t ht e]

/-- the support of gate i below R. -/
def sup (R : Nat) (w : Nat → Nat → Nat) (i : Nat) : Nat → Bool := fun t => !(Nat.beq (w i t) 0) && Nat.blt t R

def supL (R : Nat) (w : Nat → Nat → Nat) : Nat → List (Nat → Bool)
  | 0 => []
  | K + 1 => sup R w K :: supL R w K

theorem memF_sup (R : Nat) (w : Nat → Nat → Nat) (i : Nat) : ∀ K, i < K → MemF (sup R w i) (supL R w K)
  | 0, h => absurd h (Nat.not_lt_zero i)
  | K + 1, h => by
    cases Nat.lt_or_ge i K with
    | inl hl => exact Or.inr (memF_sup R w i K hl)
    | inr hge =>
      have : i = K := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      rw [this]; exact Or.inl rfl

theorem sup_true (R : Nat) (w : Nat → Nat → Nat) (i t : Nat) (ht : t < R) (h0 : w i t ≠ 0) : sup R w i t = true := by
  show (!(Nat.beq (w i t) 0) && Nat.blt t R) = true
  have e1 : Nat.beq (w i t) 0 = false := by
    cases e : Nat.beq (w i t) 0 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true e) h0
  rw [e1]
  show (!false && Nat.ble (t + 1) R) = true
  rw [Nat.ble_eq_true_of_le ht]; rfl

/-- membership as a Bool. -/
def memB (t : Nat) (L : List Nat) : Bool := anyL (fun v => Nat.beq v t) L

theorem mem_of_memB (t : Nat) (L : List Nat) (h : memB t L = true) : MemL t L := by
  obtain ⟨v, hv, e⟩ := anyL_wit _ L h
  have : v = t := Nat.eq_of_beq_eq_true e
  rw [← this]; exact hv

/-- **every gate of the layer has at most one free input in its support.** -/
theorem flat_layer (R : Nat) (w : Nat → Nat → Nat) (K n T i : Nat) (hi : i < K) (t1 t2 : Nat)
    (h1 : t1 < R) (h2 : t2 < R) (w1 : w i t1 ≠ 0) (w2 : w i t2 ≠ 0)
    (f1 : memB t1 (chosenL (supL R w K) n T n) = true) (f2 : memB t2 (chosenL (supL R w K) n T n) = true) :
    t1 = t2 :=
  indep (supL R w K) n T (sup R w i) (memF_sup R w i K hi) t1 t2 (mem_of_memB _ _ f1) (mem_of_memB _ _ f2)
    (sup_true R w i t1 h1 w1) (sup_true R w i t2 h2 w2)

end LibAccFlatGate

#print axioms LibAccFlatGate.flat_gate
#print axioms LibAccFlatGate.memF_sup
#print axioms LibAccFlatGate.sup_true
#print axioms LibAccFlatGate.mem_of_memB
#print axioms LibAccFlatGate.flat_layer
