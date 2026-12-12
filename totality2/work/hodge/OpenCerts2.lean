/-
  hodge/OpenCerts2.lean — T41 cycle 140: certified open characters for m = 68 = 4·17 and m = 70 = 2·5·7 (n = 4):
  Hodge, not standard, inductive closure with standard base false (rfl).
-/
import hodge.Fermat32Open

namespace OpenCerts2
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





def U68 : List Nat := [1, 3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 53, 55, 57, 59, 61, 63, 65, 67]
def c68 : List Nat := [1, 18, 35, 38, 52, 60]
theorem c68_hodge : hodgeB 68 U68 c68 = true := rfl
theorem c68_not_std : isStd 68 c68 = false := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem c68_not_reached : reach 68 U68 6 c68 = false := rfl
def U70 : List Nat := [1, 3, 9, 11, 13, 17, 19, 23, 27, 29, 31, 33, 37, 39, 41, 43, 47, 51, 53, 57, 59, 61, 67, 69]
def c70 : List Nat := [1, 6, 43, 45, 57, 58]
theorem c70_hodge : hodgeB 70 U70 c70 = true := rfl
theorem c70_not_std : isStd 70 c70 = false := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem c70_not_reached : reach 70 U70 6 c70 = false := rfl

end OpenCerts2

#print axioms OpenCerts2.c68_hodge
#print axioms OpenCerts2.c68_not_std
#print axioms OpenCerts2.c68_not_reached
#print axioms OpenCerts2.c70_hodge
#print axioms OpenCerts2.c70_not_std
#print axioms OpenCerts2.c70_not_reached
