/-
  hodge/Fermat33Open.lean — T41 cycle 113: the open characters of X_33^4 for the method.

  c = (1, 4, 16, 22, 25, 31) and its unit multiples: Hodge, every entry ≡ 1 (mod 3) (a twisted lift from
  X_11), not a standard character, and not reached by the inductive closure with standard base
  (reach returns false, rfl). Their algebraicity is open here.
-/
import hodge.Fermat32Open

namespace Fermat33Open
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



def U33 : List Nat := [1, 2, 4, 5, 7, 8, 10, 13, 14, 16, 17, 19, 20, 23, 25, 26, 28, 29, 31, 32]
def c33 : List Nat := [1, 4, 16, 22, 25, 31]

theorem c33_hodge : hodgeB 33 U33 c33 = true := rfl
theorem c33_mod3 : c33.all (fun x => Nat.beq (x % 3) 1) = true := rfl
theorem c33_not_std : isStd 33 c33 = false := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem c33_not_reached : reach 33 U33 6 c33 = false := rfl

end Fermat33Open

#print axioms Fermat33Open.c33_hodge
#print axioms Fermat33Open.c33_mod3
#print axioms Fermat33Open.c33_not_std
#print axioms Fermat33Open.c33_not_reached
