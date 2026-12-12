/-
  hodge/FermatInductive3.lean — T41 cycle 110: inductive structure with the Aoki–Shioda standard characters
  as extra base (Hodge for every m: hodge/StdGeneral) covers every Hodge character of X_m^4 for the prime
  square m = 25 (split by smallest entry, rfl on Kamiak). Cycle half of both operations cited.
-/
import hodge.Fermat32Open

namespace FermatInductive3m25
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


def allReachFrom (m : Nat) (U : List Nat) (L a : Nat) : Bool :=
  (multis m L a).all (fun c => !(hodgeB m U (a :: c)) || reach m U (L + 1) (a :: c))

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_1 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 1 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_2 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_3 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 3 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_4 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_5 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 5 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_6 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 6 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_7 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 7 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_8 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 8 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_9 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 9 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_10 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 10 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_11 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 11 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_12 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 12 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_13 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 13 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_14 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 14 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_15 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 15 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_16 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 16 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_17 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 17 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_18 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 18 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_19 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 19 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_20 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 20 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_21 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 21 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_22 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 22 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_23 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 23 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach25_24 : allReachFrom 25 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] 5 24 = true := rfl

end FermatInductive3m25

#print axioms FermatInductive3m25.reach25_1
#print axioms FermatInductive3m25.reach25_2
#print axioms FermatInductive3m25.reach25_3
#print axioms FermatInductive3m25.reach25_4
#print axioms FermatInductive3m25.reach25_5
#print axioms FermatInductive3m25.reach25_6
#print axioms FermatInductive3m25.reach25_7
#print axioms FermatInductive3m25.reach25_8
#print axioms FermatInductive3m25.reach25_9
#print axioms FermatInductive3m25.reach25_10
#print axioms FermatInductive3m25.reach25_11
#print axioms FermatInductive3m25.reach25_12
#print axioms FermatInductive3m25.reach25_13
#print axioms FermatInductive3m25.reach25_14
#print axioms FermatInductive3m25.reach25_15
#print axioms FermatInductive3m25.reach25_16
#print axioms FermatInductive3m25.reach25_17
#print axioms FermatInductive3m25.reach25_18
#print axioms FermatInductive3m25.reach25_19
#print axioms FermatInductive3m25.reach25_20
#print axioms FermatInductive3m25.reach25_21
#print axioms FermatInductive3m25.reach25_22
#print axioms FermatInductive3m25.reach25_23
#print axioms FermatInductive3m25.reach25_24
