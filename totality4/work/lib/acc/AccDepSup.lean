/-
  lib/acc/AccDepSup.lean — T46 shared library (P vs NP cell 5' round 1732, route (c1) of round 1730, depth D).
  Dependency support of a whole layered circuit (LibAccW5SplitG.upG over a list of layers): depB G L i t is true
  when input t reaches output gate i along gates with nonzero weights (gate indices below the bound G). Output i
  depends only on the inputs in its support (upG_dep). With the supports of all K outputs fed to the greedy free
  set of LibAccSmallLayer, every output reaches at most one free input (dep_flat) and is a function of that input
  once the other inputs are fixed (dep_gate). This is the depth-D form of LibAccCompSup, with no pruning.
    depB, bndOK, depB_lt, depB_step, upG_dep, depL, memF_dep, dep_flat, dep_gate
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCompSup
import lib.acc.AccFlatLayB

namespace LibAccDepSup
set_option autoImplicit false
open LibAccW5SplitG (layG upG)
open LibAccW5Reach (orN)
open LibAccSmallLayer (MemF chosenL indep)
open LibAccFlatGate (memB mem_of_memB)
open LibAccFlatLayB (orN_true)

/-- input t reaches output i of the layer list (gate indices below G). -/
def depB (G : Nat) : List LibAccDepGen.Lay → Nat → Nat → Bool
  | [], i, t => Nat.beq i t
  | (R, w, _) :: L, i, t => orN (fun j => depB G L i j && !(Nat.beq (w j t) 0)) G && Nat.blt t R

/-- every layer reads at most G values. -/
def bndOK (G : Nat) : List LibAccDepGen.Lay → Prop
  | [] => True
  | (R, _, _) :: L => R ≤ G ∧ bndOK G L

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

theorem blt_lt (t R : Nat) (h : Nat.blt t R = true) : t < R := Nat.le_of_ble_eq_true h

theorem lt_blt (t R : Nat) (h : t < R) : Nat.blt t R = true := Nat.ble_eq_true_of_le h

/-- supports stay below the bound. -/
theorem depB_lt (G : Nat) (i : Nat) (hi : i < G) : ∀ (L : List LibAccDepGen.Lay), bndOK G L →
    ∀ t, depB G L i t = true → t < G
  | [], _, t, h => by
    have : i = t := Nat.eq_of_beq_eq_true h
    rw [← this]; exact hi
  | (R, _, _) :: _, hb, t, h => Nat.lt_of_lt_of_le (blt_lt t R (and_r h)) hb.1

/-- one step down the circuit. -/
theorem depB_step (G R : Nat) (w h : Nat → Nat → Nat) (L : List LibAccDepGen.Lay) (i j t : Nat) (hj : j < G)
    (hd : depB G L i j = true) (hw : w j t ≠ 0) (ht : t < R) : depB G ((R, w, h) :: L) i t = true := by
  show (orN (fun j => depB G L i j && !(Nat.beq (w j t) 0)) G && Nat.blt t R) = true
  have e1 : Nat.beq (w j t) 0 = false := by
    cases e : Nat.beq (w j t) 0 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true e) hw
  have e2 : (depB G L i j && !(Nat.beq (w j t) 0)) = true := by rw [hd, e1]; rfl
  rw [orN_true _ j e2 G hj, lt_blt t R ht]; rfl

/-- **upG_dep**: an output depends only on the inputs in its support. -/
theorem upG_dep (G : Nat) : ∀ (L : List LibAccDepGen.Lay) (v v' : Nat → Nat) (i : Nat), i < G → bndOK G L →
    (∀ t, depB G L i t = true → v t = v' t) → upG L v i = upG L v' i
  | [], v, v', i, _, _, hs => hs i (LibAccSmallLayer.beq_self i)
  | (R, w, h) :: L, v, v', i, hi, hb, hs =>
    upG_dep G L (layG R w h v) (layG R w h v') i hi hb.2 (fun j hj =>
      LibAccCompSup.lay_supp R w h v v' j (fun t ht hw =>
        hs t (depB_step G R w h L i j t (depB_lt G i hi L hb.2 j hj) hj hw ht)))

/-- the supports of the outputs i < K. -/
def depL (G : Nat) (L : List LibAccDepGen.Lay) : Nat → List (Nat → Bool)
  | 0 => []
  | K + 1 => (fun t => depB G L K t) :: depL G L K

theorem memF_dep (G : Nat) (L : List LibAccDepGen.Lay) (i : Nat) : ∀ K, i < K → MemF (fun t => depB G L i t) (depL G L K)
  | 0, h => absurd h (Nat.not_lt_zero i)
  | K + 1, h => by
    cases Nat.lt_or_ge i K with
    | inl hl => exact Or.inr (memF_dep G L i K hl)
    | inr hge =>
      have : i = K := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      rw [this]; exact Or.inl rfl

/-- **dep_flat**: after the greedy free set of the supports, every output reaches at most one free input. -/
theorem dep_flat (G : Nat) (L : List LibAccDepGen.Lay) (K n T i : Nat) (hi : i < K) (t1 t2 : Nat)
    (d1 : depB G L i t1 = true) (d2 : depB G L i t2 = true)
    (f1 : memB t1 (chosenL (depL G L K) n T n) = true) (f2 : memB t2 (chosenL (depL G L K) n T n) = true) :
    t1 = t2 :=
  indep (depL G L K) n T (fun t => depB G L i t) (memF_dep G L i K hi) t1 t2 (mem_of_memB _ _ f1)
    (mem_of_memB _ _ f2) d1 d2

/-- **dep_gate**: such an output is a function of its one free input once the other inputs are fixed. -/
theorem dep_gate (G : Nat) (L : List LibAccDepGen.Lay) (i u : Nat) (hi : i < G) (hb : bndOK G L) (fr : Nat → Bool)
    (v v' : Nat → Nat) (hone : ∀ t, depB G L i t = true → fr t = true → t = u)
    (hoff : ∀ t, fr t = false → v t = v' t) (hu : v u = v' u) : upG L v i = upG L v' i :=
  upG_dep G L v v' i hi hb (fun t hd => by
    cases e : fr t with
    | true => rw [hone t hd e, hu]
    | false => exact hoff t e)

end LibAccDepSup

#print axioms LibAccDepSup.and_l
#print axioms LibAccDepSup.and_r
#print axioms LibAccDepSup.blt_lt
#print axioms LibAccDepSup.lt_blt
#print axioms LibAccDepSup.depB_lt
#print axioms LibAccDepSup.depB_step
#print axioms LibAccDepSup.upG_dep
#print axioms LibAccDepSup.memF_dep
#print axioms LibAccDepSup.dep_flat
#print axioms LibAccDepSup.dep_gate
