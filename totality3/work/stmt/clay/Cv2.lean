/-
  stmt/clay/Cv2 — T45C-b3 toolkit: sums over index pairs (a, b) with a + b fixed.
      cv2 F i j = F i j + F (i-1) (j+1) + ... + F 0 (i+j)
  cv f g i j = cv2 (fun a b => f a * g b) i j (cv_eq), linearity (cv2_add, cv2_smul, cv2_neg), and congruence
  for summands that agree on the pairs with a + b = i + j (cv2_congr), which lets the scalar identities of
  stmt/clay/PQId be used under the sum.  Lean 4 core only, no axioms.
-/
import stmt.clay.CoefT

namespace Open.YangMillsC.Cv2

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.CoefT LibRing

def cv2 (F : Nat → Nat → Q) : Nat → Nat → Q
  | 0, j => F 0 j
  | i + 1, j => ratR.add (F (i + 1) j) (cv2 F i (j + 1))

theorem cv_eq (f g : Nat → Q) : ∀ i j, cv f g i j = cv2 (fun a b => ratR.mul (f a) (g b)) i j
  | 0, _ => rfl
  | i + 1, j => by
    show ratR.add (ratR.mul (f (i + 1)) (g j)) (cv f g i (j + 1)) = ratR.add (ratR.mul (f (i + 1)) (g j)) _
    rw [cv_eq f g i (j + 1)]

theorem cv2_add (F G : Nat → Nat → Q) : ∀ i j,
    cv2 (fun a b => ratR.add (F a b) (G a b)) i j = ratR.add (cv2 F i j) (cv2 G i j)
  | 0, _ => rfl
  | i + 1, j => by
    show ratR.add (ratR.add (F (i + 1) j) (G (i + 1) j)) (cv2 (fun a b => ratR.add (F a b) (G a b)) i (j + 1)) =
      ratR.add (ratR.add (F (i + 1) j) (cv2 F i (j + 1))) (ratR.add (G (i + 1) j) (cv2 G i (j + 1)))
    rw [cv2_add F G i (j + 1)]; lib_ring

theorem cv2_smul (c : Q) (F : Nat → Nat → Q) : ∀ i j,
    cv2 (fun a b => ratR.mul c (F a b)) i j = ratR.mul c (cv2 F i j)
  | 0, _ => rfl
  | i + 1, j => by
    show ratR.add (ratR.mul c (F (i + 1) j)) (cv2 (fun a b => ratR.mul c (F a b)) i (j + 1)) =
      ratR.mul c (ratR.add (F (i + 1) j) (cv2 F i (j + 1)))
    rw [cv2_smul c F i (j + 1)]; lib_ring

theorem cv2_zero : ∀ i j, cv2 (fun _ _ => ratR.zero) i j = ratR.zero
  | 0, _ => rfl
  | i + 1, j => by
    show ratR.add ratR.zero (cv2 (fun _ _ => ratR.zero) i (j + 1)) = ratR.zero
    rw [cv2_zero i (j + 1)]; lib_ring

theorem succ_add' (i j : Nat) : i + 1 + j = i + (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih => show Nat.succ (i + 1 + j) = Nat.succ (i + (j + 1)); rw [ih]

/-- summands that agree on every pair (a, b) with a + b = i + j give the same sum -/
theorem cv2_congr (F G : Nat → Nat → Q) : ∀ i j, (∀ a b, a + b = i + j → F a b = G a b) → cv2 F i j = cv2 G i j
  | 0, j, h => h 0 j rfl
  | i + 1, j, h => by
    show ratR.add (F (i + 1) j) (cv2 F i (j + 1)) = ratR.add (G (i + 1) j) (cv2 G i (j + 1))
    have hi : ∀ a b, a + b = i + (j + 1) → F a b = G a b := fun a b hab => h a b (hab.trans (succ_add' i j).symm)
    rw [h (i + 1) j rfl, cv2_congr F G i (j + 1) hi]

end Open.YangMillsC.Cv2

#print axioms Open.YangMillsC.Cv2.cv_eq
#print axioms Open.YangMillsC.Cv2.cv2_add
#print axioms Open.YangMillsC.Cv2.cv2_smul
#print axioms Open.YangMillsC.Cv2.cv2_zero
#print axioms Open.YangMillsC.Cv2.succ_add'
#print axioms Open.YangMillsC.Cv2.cv2_congr
