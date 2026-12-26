/-
  lib/acc/AccSqAdd.lean — T46 shared library, P vs NP cell 5' (round 1200, wall W66beta, beta = 1 branch).
  sq_add: if no standard MOD_6 gate of G reads both inputs i and j (noPair, i /= j), the number of gates on is
  additive on every square over i and j: c11 + c00 = c10 + c01 (input for AccW66Pair.w66pair).
    wAt, setB, cntW_set (a gate ignores a position of weight 0), setB_comm, gW_set, add_step.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW66Pair
namespace LibAccSqAdd
open LibAccXm6W (cntW gW cntGW)

/-- The weight of position i. -/
def wAt : List Nat → Nat → Nat
  | [], _ => 0
  | w :: _, 0 => w
  | _ :: ws, k + 1 => wAt ws k

/-- Set position i of x to a. -/
def setB : List Bool → Nat → Bool → List Bool
  | [], _, _ => []
  | _ :: x, 0, a => a :: x
  | b :: x, k + 1, a => b :: setB x k a

theorem cntW_set : ∀ (ws : List Nat) (x : List Bool) (i : Nat) (a : Bool), wAt ws i = 0 →
    cntW ws (setB x i a) = cntW ws x
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | w :: ws, b :: x, 0, a, h => by
    have h' : w = 0 := h
    show cond a (w + cntW ws x) (cntW ws x) = cond b (w + cntW ws x) (cntW ws x)
    rw [h', Nat.zero_add]; cases a <;> cases b <;> rfl
  | w :: ws, b :: x, i + 1, a, h => by
    show cond b (w + cntW ws (setB x i a)) (cntW ws (setB x i a)) = cond b (w + cntW ws x) (cntW ws x)
    rw [cntW_set ws x i a h]

theorem setB_comm : ∀ (x : List Bool) (i j : Nat) (a b : Bool), i ≠ j →
    setB (setB x i a) j b = setB (setB x j b) i a
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, 0, _, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _, _ => rfl
  | c :: x, i + 1, j + 1, a, b, h => by
    show c :: setB (setB x i a) j b = c :: setB (setB x j b) i a
    rw [setB_comm x i j a b (fun e => h (congrArg (· + 1) e))]

theorem gW_set (ws : List Nat) (c : Nat) (x : List Bool) (i : Nat) (a : Bool) (h : wAt ws i = 0) :
    gW ws c (setB x i a) = gW ws c x := by
  unfold gW; rw [cntW_set ws x i a h]

/-- No gate reads both i and j. -/
def noPair (i j : Nat) : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, _) :: G => (wAt ws i = 0 ∨ wAt ws j = 0) ∧ noPair i j G

theorem add_step (g11 g00 g10 g01 : Bool) (r11 r00 r10 r01 : Nat) (h : r11 + r00 = r10 + r01)
    (hg : (g11 = g01 ∧ g10 = g00) ∨ (g11 = g10 ∧ g01 = g00)) :
    cond g11 (r11 + 1) r11 + cond g00 (r00 + 1) r00 = cond g10 (r10 + 1) r10 + cond g01 (r01 + 1) r01 := by
  have k2 : (r11 + 1) + (r00 + 1) = (r10 + 1) + (r01 + 1) := by
    rw [show (r11 + 1) + (r00 + 1) = (r11 + r00) + 2 by lib_nat, h]; lib_nat
  have kA : (r11 + 1) + r00 = (r10 + 1) + r01 := by
    rw [show (r11 + 1) + r00 = (r11 + r00) + 1 by lib_nat, h]; lib_nat
  have kB : (r11 + 1) + r00 = r10 + (r01 + 1) := by
    rw [show (r11 + 1) + r00 = (r11 + r00) + 1 by lib_nat, h]; lib_nat
  have kC : r11 + (r00 + 1) = (r10 + 1) + r01 := by
    rw [show r11 + (r00 + 1) = (r11 + r00) + 1 by lib_nat, h]; lib_nat
  have kD : r11 + (r00 + 1) = r10 + (r01 + 1) := by
    rw [show r11 + (r00 + 1) = (r11 + r00) + 1 by lib_nat, h]; lib_nat
  cases hg with
  | inl hg =>
    rw [hg.1, hg.2]
    cases g01 <;> cases g00
    · exact h
    · exact kC
    · exact kB
    · exact k2
  | inr hg =>
    rw [hg.1, hg.2]
    cases g10 <;> cases g00
    · exact h
    · exact kD
    · exact kA
    · exact k2

/-- **sq_add.** If no gate reads both inputs i and j (i ≠ j), the number of gates on is additive on every square
    over i and j. -/
theorem sq_add (i j : Nat) (hij : i ≠ j) (x : List Bool) : ∀ G : List (List Nat × Nat), noPair i j G →
    cntGW G (setB (setB x i true) j true) + cntGW G (setB (setB x i false) j false) =
      cntGW G (setB (setB x i true) j false) + cntGW G (setB (setB x i false) j true)
  | [], _ => rfl
  | (ws, c) :: G, h => by
    have ih := sq_add i j hij x G h.2
    show cond (gW ws c (setB (setB x i true) j true)) (cntGW G (setB (setB x i true) j true) + 1)
          (cntGW G (setB (setB x i true) j true)) +
        cond (gW ws c (setB (setB x i false) j false)) (cntGW G (setB (setB x i false) j false) + 1)
          (cntGW G (setB (setB x i false) j false)) =
      cond (gW ws c (setB (setB x i true) j false)) (cntGW G (setB (setB x i true) j false) + 1)
          (cntGW G (setB (setB x i true) j false)) +
        cond (gW ws c (setB (setB x i false) j true)) (cntGW G (setB (setB x i false) j true) + 1)
          (cntGW G (setB (setB x i false) j true))
    apply add_step _ _ _ _ _ _ _ _ ih
    cases h.1 with
    | inl hi =>
      refine Or.inl ⟨?_, ?_⟩
      · rw [setB_comm x i j true true hij, setB_comm x i j false true hij, gW_set ws c _ i true hi,
          gW_set ws c _ i false hi]
      · rw [setB_comm x i j true false hij, setB_comm x i j false false hij, gW_set ws c _ i true hi,
          gW_set ws c _ i false hi]
    | inr hj =>
      refine Or.inr ⟨?_, ?_⟩
      · rw [gW_set ws c _ j true hj, gW_set ws c _ j false hj]
      · rw [gW_set ws c _ j true hj, gW_set ws c _ j false hj]

end LibAccSqAdd

#print axioms LibAccSqAdd.sq_add
#print axioms LibAccSqAdd.add_step
#print axioms LibAccSqAdd.gW_set
#print axioms LibAccSqAdd.setB_comm
#print axioms LibAccSqAdd.cntW_set
