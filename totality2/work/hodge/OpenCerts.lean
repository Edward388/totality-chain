/-
  hodge/OpenCerts.lean — T41 cycle 128: certified open characters of the method for m = 36 and m = 56 (n = 4):
  Hodge, not standard, and the inductive closure with standard base returns false (rfl).
-/
import hodge.Fermat32Open

namespace OpenCerts
open FermatGens Fermat25Std Fermat32Open

def subs : List Nat → List (List Nat)
  | [] => [[]]
  | x :: l => (subs l).map (x :: ·) ++ subs l

def lsumN : List Nat → Nat
  | [] => 0
  | x :: l => x + lsumN l

def compl (c s : List Nat) : List Nat := (sub c s).getD []

/-- one split step, given the closure at smaller fuel -/
def splitOK (m : Nat) (U : List Nat) (rec : List Nat → Bool) (c A : List Nat) : Bool :=
  let B := compl c A
  let s := lsumN A % m
  if Nat.beq s 0 then
    !A.isEmpty && !B.isEmpty && hodgeB m U A && hodgeB m U B && rec A && rec B
  else
    let A2 := (m - s) :: A
    let B2 := s :: B
    Nat.blt A2.length c.length && Nat.blt B2.length c.length &&
      hodgeB m U A2 && hodgeB m U B2 && rec A2 && rec B2

def anySplit (m : Nat) (U : List Nat) (rec : List Nat → Bool) (c : List Nat) : List (List Nat) → Bool
  | [] => false
  | A :: As => splitOK m U rec c A || anySplit m U rec c As

def isStd (m : Nat) (c : List Nat) : Bool :=
  (List.range (m + 1)).any (fun d => Nat.blt 1 d && Nat.beq (m % d) 0 &&
    (List.range m).any (fun a => sameMS c (std m d a)))

def reach (m : Nat) (U : List Nat) : Nat → List Nat → Bool
  | 0, c => Nat.blt c.length 5 || isStd m c
  | f + 1, c => Nat.blt c.length 5 || isStd m c || anySplit m U (reach m U f) c (subs c)

def allReach (m : Nat) (U : List Nat) (L : Nat) : Bool :=
  (multis m L 1).all (fun c => !(hodgeB m U c) || reach m U L c)




def U36 : List Nat := [1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35]
def c36 : List Nat := [1, 4, 13, 27, 29, 34]
theorem c36_hodge : hodgeB 36 U36 c36 = true := rfl
theorem c36_not_std : isStd 36 c36 = false := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem c36_not_reached : reach 36 U36 6 c36 = false := rfl
def U56 : List Nat := [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39, 41, 43, 45, 47, 51, 53, 55]
def c56 : List Nat := [1, 9, 29, 37, 42, 50]
theorem c56_hodge : hodgeB 56 U56 c56 = true := rfl
theorem c56_not_std : isStd 56 c56 = false := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem c56_not_reached : reach 56 U56 6 c56 = false := rfl

end OpenCerts

#print axioms OpenCerts.c36_hodge
#print axioms OpenCerts.c36_not_std
#print axioms OpenCerts.c36_not_reached
#print axioms OpenCerts.c56_hodge
#print axioms OpenCerts.c56_not_std
#print axioms OpenCerts.c56_not_reached
