/-
  hodge/OpenCerts3.lean — T41 cycle 150: certified open characters for m = 76 = 4·19 and m = 78 = 2·3·13 (n = 4):
  Hodge, not standard, inductive closure with standard base false (rfl).
-/
import hodge.Fermat32Open

namespace OpenCerts3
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





def U76 : List Nat := [1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 59, 61, 63, 65, 67, 69, 71, 73, 75]
def c76 : List Nat := [1, 20, 39, 42, 58, 68]
theorem c76_hodge : hodgeB 76 U76 c76 = true := rfl
set_option maxRecDepth 100000 in
theorem c76_not_std : isStd 76 c76 = false := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem c76_not_reached : reach 76 U76 6 c76 = false := rfl
def U78 : List Nat := [1, 5, 7, 11, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61, 67, 71, 73, 77]
def c78 : List Nat := [1, 6, 12, 64, 75, 76]
theorem c78_hodge : hodgeB 78 U78 c78 = true := rfl
set_option maxRecDepth 100000 in
theorem c78_not_std : isStd 78 c78 = false := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem c78_not_reached : reach 78 U78 6 c78 = false := rfl

end OpenCerts3

#print axioms OpenCerts3.c76_hodge
#print axioms OpenCerts3.c76_not_std
#print axioms OpenCerts3.c76_not_reached
#print axioms OpenCerts3.c78_hodge
#print axioms OpenCerts3.c78_not_std
#print axioms OpenCerts3.c78_not_reached
