/-
  lib/GaussJordan.lean — T46 shared library, cycle 112: Gauss–Jordan inverse computation + certificate.

  n×n matrices over a field K (decidable equality, inverse function inv) as lists of lists:
    gjInv n inv M       eliminates [M | I] and returns the right half (no correctness proof; the result is checked)
    toMat               list matrix → LibMat.Mat
    kernel_zero         if leftInvB (toMat (gjInv M)) (toMat M) = true then M x = 0 ⇒ x = 0
    tests: checked by decide on matrices over 𝔽₂ and 𝔽₅
  (Turns agent2 BSD cycle 115's 𝔽₂ elimination (rank only, by rfl) into a "kernel is 0" theorem: gjInv builds the inverse and MatCert checks it.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MatCert
import lib.ListLemmas

namespace LibGJ
open LibSemi LibSum LibMat LibMatCert

variable {R : Type} [DecidableEq R] (K : DetChain.CRing R) (inv : R → R)

def getD' : List R → R → Nat → R
  | [], d, _ => d
  | a :: _, _, 0 => a
  | _ :: t, d, j + 1 => getD' t d j

def setAt : List R → R → Nat → List R
  | [], _, _ => []
  | _ :: t, x, 0 => x :: t
  | a :: t, x, j + 1 => a :: setAt t x j

def rowsGet : List (List R) → Nat → List R
  | [], _ => []
  | r :: _, 0 => r
  | _ :: t, j + 1 => rowsGet t j

def rowsSet : List (List R) → List R → Nat → List (List R)
  | [], _, _ => []
  | _ :: t, r, 0 => r :: t
  | a :: t, r, j + 1 => a :: rowsSet t r j

def rowSub (r s : List R) (c : R) : List R := List.zipWith (fun a b => K.add a (K.neg (K.mul c b))) r s
def rowScale (r : List R) (c : R) : List R := r.map (K.mul c)

/-- Find the pivot row for column c (starting at c, fuel f). -/
def findPiv (M : List (List R)) (c : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, r => cond (decide (getD' (rowsGet M r) K.zero c = K.zero)) (findPiv M c f (r + 1)) (some r)

def swapRows (M : List (List R)) (a b : Nat) : List (List R) :=
  rowsSet (rowsSet M (rowsGet M b) a) (rowsGet M a) b

/-- Subtract multiples of pivot row c from every other row. -/
def elimAll (M : List (List R)) (c : Nat) : Nat → List (List R)
  | 0 => M
  | i + 1 =>
    let M' := elimAll M c i
    cond (Nat.beq i c) M'
      (rowsSet M' (rowSub K (rowsGet M' i) (rowsGet M' c) (getD' (rowsGet M' i) K.zero c)) i)

def stepCol (n : Nat) (M : List (List R)) (c : Nat) : List (List R) :=
  match findPiv K M c n c with
  | none => M
  | some r =>
    let M1 := swapRows M c r
    let pr := rowsGet M1 c
    let M2 := rowsSet M1 (rowScale K pr (inv (getD' pr K.zero c))) c
    elimAll K M2 c n

def gjLoop (n : Nat) : List (List R) → Nat → List (List R)
  | M, 0 => M
  | M, c + 1 => stepCol K inv n (gjLoop n M c) c

def identL (n : Nat) : List (List R) :=
  (LibList.rangeL n).map (fun i => (LibList.rangeL n).map (fun j => cond (Nat.beq i j) K.one K.zero))

def gjInv (n : Nat) (M : List (List R)) : List (List R) :=
  let A := List.zipWith (fun r e => r ++ e) M (identL K n)
  (gjLoop K inv n A n).map (fun r => r.drop n)

def toMat (M : List (List R)) : Mat R := fun i j => getD' (rowsGet M i) K.zero j

/-- **Certified zero kernel.** -/
theorem kernel_zero (n : Nat) (M : List (List R))
    (h : leftInvB (toSemi K) n (toMat K (gjInv K inv n M)) (toMat K M) = true)
    (x : Nat → R) (hx : ∀ i, i < n → mvec (toSemi K) n (toMat K M) x i = K.zero) : ∀ i, i < n → x i = K.zero :=
  inj_of_left_inv (toSemi K) n _ _ (leftInvB_sound (toSemi K) n _ _ h) x hx

end LibGJ

section test
open LibGJ LibMod LibMatCert
instance : DecidableEq (ZN 4) := LibEulerCrit.decZN 4
/-- Inverse in 𝔽₅: x^3 (x^4 = 1). -/
def inv5 (x : ZN 4) : ZN 4 := (znR 4).mul x ((znR 4).mul x x)
def M5 : List (List (ZN 4)) := [[mk 4 2, mk 4 1, mk 4 0], [mk 4 1, mk 4 3, mk 4 1], [mk 4 0, mk 4 1, mk 4 4]]
example : leftInvB (LibSum.toSemi (znR 4)) 3 (toMat (znR 4) (gjInv (znR 4) inv5 3 M5)) (toMat (znR 4) M5) = true := by decide
def M2 : List (List (ZN 1)) := [[mk 1 1, mk 1 1, mk 1 0], [mk 1 0, mk 1 1, mk 1 1], [mk 1 1, mk 1 0, mk 1 0]]
example : leftInvB (LibSum.toSemi (znR 1)) 3 (toMat (znR 1) (gjInv (znR 1) id 3 M2)) (toMat (znR 1) M2) = true := by decide
end test

#print axioms LibGJ.kernel_zero
