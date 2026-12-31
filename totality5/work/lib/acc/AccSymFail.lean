/-
  lib/acc/AccSymFail.lean — T46 shared library, P vs NP cell 5' (round 1209, W66fix: correction gates must be
  asymmetric).
  sym_fail: no depth-2 circuit of standard MOD_6 gates that all read every input with one common weight (symG), with
  any top phi, computes the second count bit on n >= 6 inputs: the all-zero input and an input with six ones get the
  same gate count (cnt_rep, gW_rep: the gate value is 6-periodic in |x|), while e2 differs (C(6,2) = 15 is odd).
    cntW_rep, cntB_rep, par6, tri6, lenRep, lenApp.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW66Tri
namespace LibAccSymFail
open LibMod (md md_add_mul md_add md_lt)
open LibAccB2Walsh (par cntB)
open LibAccXm6W (cntW gW cntGW)
open LibAccXm6Sep (ch2)
open LibAccE2Polar (e2)

/-- All gates read every input with one common weight. -/
def symG (n : Nat) : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, _) :: G => (∃ v, ws = List.replicate n v) ∧ symG n G

theorem cntW_rep (v : Nat) : ∀ (n : Nat) (x : List Bool), x.length = n → cntW (List.replicate n v) x = v * cntB x
  | 0, [], _ => rfl
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | n + 1, b :: x, h => by
    show cond b (v + cntW (List.replicate n v) x) (cntW (List.replicate n v) x) = v * cond b (cntB x + 1) (cntB x)
    rw [cntW_rep v n x (Nat.succ.inj h)]
    cases b
    · rfl
    · show v + v * cntB x = v * (cntB x + 1)
      generalize cntB x = k; lib_nat

theorem par6 : ∀ v : Nat, par (6 * v) = false
  | 0 => rfl
  | k + 1 => by
    show par (6 * k + 6) = false
    rw [LibAccB2Walsh.par_add, par6 k]; rfl

theorem tri6 (t : Nat) : ∀ v : Nat, LibAccXm3Par.triB false true true (t + 6 * v) = LibAccXm3Par.triB false true true t
  | 0 => rfl
  | k + 1 => by
    show LibAccXm3Par.triB false true true (t + 6 * k + 3 + 3) = _
    exact tri6 t k

theorem lenRep (b : Bool) : ∀ k : Nat, (List.replicate k b).length = k
  | 0 => rfl
  | k + 1 => by show (List.replicate k b).length + 1 = k + 1; rw [lenRep b k]

theorem lenApp : ∀ (a b : List Bool), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [lenApp a b]; generalize a.length = p; generalize b.length = q; lib_nat

/-- Gate values of a symmetric gate agree on two inputs whose counts differ by 6. -/
theorem gW_rep (n v c : Nat) (x y : List Bool) (hx : x.length = n) (hy : y.length = n) (hc : cntB y = cntB x + 6) :
    gW (List.replicate n v) c y = gW (List.replicate n v) c x := by
  unfold gW
  rw [cntW_rep v n x hx, cntW_rep v n y hy, hc]
  have e : v * (cntB x + 6) + c = (v * cntB x + c) + 6 * v := by generalize cntB x = k; lib_nat
  rw [e]
  rw [LibAccB2Walsh.par_add (v * cntB x + c) (6 * v), par6 v, tri6]
  cases par (v * cntB x + c) <;> rfl

theorem cnt_rep (n : Nat) (x y : List Bool) (hx : x.length = n) (hy : y.length = n) (hc : cntB y = cntB x + 6) :
    ∀ G, symG n G → cntGW G y = cntGW G x
  | [], _ => rfl
  | (ws, c) :: G, h => by
    obtain ⟨v, hv⟩ := h.1
    show cond (gW ws c y) (cntGW G y + 1) (cntGW G y) = cond (gW ws c x) (cntGW G x + 1) (cntGW G x)
    rw [cnt_rep n x y hx hy hc G h.2, hv, gW_rep n v c x y hx hy hc]

theorem cntB_rep : ∀ (k : Nat) (b : Bool), cntB (List.replicate k b) = cond b k 0
  | 0, b => by cases b <;> rfl
  | k + 1, b => by
    show cond b (cntB (List.replicate k b) + 1) (cntB (List.replicate k b)) = cond b (k + 1) 0
    rw [cntB_rep k b]; cases b <;> rfl

/-- **sym_fail.** No depth-2 circuit of standard MOD_6 gates that all read every input with one common weight, with
    any top, computes the second count bit on n >= 6 inputs (the count is 6-periodic in |x|, the bit is not). -/
theorem sym_fail (k : Nat) (G : List (List Nat × Nat)) (hG : symG (k + 6) G) (φ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = k + 6 → φ (cntGW G x) = e2 x) : False := by
  let x := List.replicate (k + 6) false
  let y := List.replicate 6 true ++ List.replicate k false
  have hx : x.length = k + 6 := lenRep false (k + 6)
  have hy : y.length = k + 6 := by
    show (List.replicate 6 true ++ List.replicate k false).length = k + 6
    rw [lenApp, lenRep, lenRep, Nat.add_comm]
  have cB : ∀ (a : List Bool) (b : List Bool), cntB (a ++ b) = cntB a + cntB b := by
    intro a b
    induction a with
    | nil => exact (Nat.zero_add _).symm
    | cons c a ih =>
      show cond c (cntB (a ++ b) + 1) (cntB (a ++ b)) = cond c (cntB a + 1) (cntB a) + cntB b
      rw [ih]; cases c
      · rfl
      · show cntB a + cntB b + 1 = cntB a + 1 + cntB b
        generalize cntB a = p; generalize cntB b = q; lib_nat
  have hcnt : cntB y = cntB x + 6 := by
    show cntB (List.replicate 6 true ++ List.replicate k false) = cntB (List.replicate (k + 6) false) + 6
    rw [cB, cntB_rep, cntB_rep, cntB_rep]; rfl
  have e := cnt_rep (k + 6) x y hx hy hcnt G hG
  have h1 := hc x hx
  have h2 := hc y hy
  rw [e, h1] at h2
  have ex : e2 x = false := by
    show par (ch2 (cntB (List.replicate (k + 6) false))) = false
    rw [cntB_rep]; rfl
  have ey : e2 y = true := by
    show par (ch2 (cntB y)) = true
    rw [hcnt]
    show par (ch2 (cntB (List.replicate (k + 6) false) + 6)) = true
    rw [cntB_rep]; rfl
  rw [ex, ey] at h2
  exact Bool.noConfusion h2

end LibAccSymFail

#print axioms LibAccSymFail.sym_fail
#print axioms LibAccSymFail.cnt_rep
#print axioms LibAccSymFail.gW_rep
#print axioms LibAccSymFail.cntW_rep
#print axioms LibAccSymFail.cntB_rep
#print axioms LibAccSymFail.par6
#print axioms LibAccSymFail.tri6
#print axioms LibAccSymFail.lenRep
#print axioms LibAccSymFail.lenApp
