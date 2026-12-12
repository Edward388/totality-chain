/-
  hodge/FermatInductive2.lean — T41 cycle 69: the inductive structure (with connecting characters) reaches every
  Hodge character of length 6 (n = 4) for m = 18, 20, 21 from surfaces (Lefschetz), checked by rfl, split by the smallest entry a (allReachFrom; every nondecreasing
  character of length 6 is a :: c with c nondecreasing from a), with
  allReach (same definition as FermatInductive) (compiled on Kamiak).
-/
import hodge.FermatGens

namespace FermatInductive2
open FermatGens

-- the definitions of FermatInductive (repeated: that file is checked on Kamiak, not a lake root)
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

def reach (m : Nat) (U : List Nat) : Nat → List Nat → Bool
  | 0, c => Nat.blt c.length 5
  | f + 1, c => Nat.blt c.length 5 || anySplit m U (reach m U f) c (subs c)

def allReach (m : Nat) (U : List Nat) (L : Nat) : Bool :=
  (multis m L 1).all (fun c => !(hodgeB m U c) || reach m U L c)



/-- the check restricted to characters whose smallest entry is a (split for memory) -/
def allReachFrom (m : Nat) (U : List Nat) (L a : Nat) : Bool :=
  (multis m L a).all (fun c => !(hodgeB m U (a :: c)) || reach m U (L + 1) (a :: c))

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_1 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 1 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_2 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_3 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 3 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_4 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_5 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 5 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_6 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 6 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_7 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 7 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_8 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 8 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_9 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 9 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_10 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 10 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_11 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 11 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_12 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 12 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_13 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 13 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_14 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 14 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_15 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 15 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_16 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 16 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach18_6_17 : allReachFrom 18 [1, 5, 7, 11, 13, 17] 5 17 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_1 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 1 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_2 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_3 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 3 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_4 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_5 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 5 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_6 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 6 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_7 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 7 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_8 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 8 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_9 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 9 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_10 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 10 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_11 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 11 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_12 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 12 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_13 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 13 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_14 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 14 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_15 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 15 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_16 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 16 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_17 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 17 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_18 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 18 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach20_6_19 : allReachFrom 20 [1, 3, 7, 9, 11, 13, 17, 19] 5 19 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_1 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 1 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_2 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_3 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 3 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_4 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_5 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 5 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_6 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 6 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_7 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 7 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_8 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 8 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_9 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 9 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_10 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 10 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_11 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 11 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_12 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 12 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_13 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 13 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_14 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 14 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_15 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 15 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_16 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 16 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_17 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 17 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_18 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 18 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_19 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 19 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach21_6_20 : allReachFrom 21 [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] 5 20 = true := rfl

end FermatInductive2

#print axioms FermatInductive2.reach18_6_1
#print axioms FermatInductive2.reach18_6_2
#print axioms FermatInductive2.reach18_6_3
#print axioms FermatInductive2.reach18_6_4
#print axioms FermatInductive2.reach18_6_5
#print axioms FermatInductive2.reach18_6_6
#print axioms FermatInductive2.reach18_6_7
#print axioms FermatInductive2.reach18_6_8
#print axioms FermatInductive2.reach18_6_9
#print axioms FermatInductive2.reach18_6_10
#print axioms FermatInductive2.reach18_6_11
#print axioms FermatInductive2.reach18_6_12
#print axioms FermatInductive2.reach18_6_13
#print axioms FermatInductive2.reach18_6_14
#print axioms FermatInductive2.reach18_6_15
#print axioms FermatInductive2.reach18_6_16
#print axioms FermatInductive2.reach18_6_17
#print axioms FermatInductive2.reach20_6_1
#print axioms FermatInductive2.reach20_6_2
#print axioms FermatInductive2.reach20_6_3
#print axioms FermatInductive2.reach20_6_4
#print axioms FermatInductive2.reach20_6_5
#print axioms FermatInductive2.reach20_6_6
#print axioms FermatInductive2.reach20_6_7
#print axioms FermatInductive2.reach20_6_8
#print axioms FermatInductive2.reach20_6_9
#print axioms FermatInductive2.reach20_6_10
#print axioms FermatInductive2.reach20_6_11
#print axioms FermatInductive2.reach20_6_12
#print axioms FermatInductive2.reach20_6_13
#print axioms FermatInductive2.reach20_6_14
#print axioms FermatInductive2.reach20_6_15
#print axioms FermatInductive2.reach20_6_16
#print axioms FermatInductive2.reach20_6_17
#print axioms FermatInductive2.reach20_6_18
#print axioms FermatInductive2.reach20_6_19
#print axioms FermatInductive2.reach21_6_1
#print axioms FermatInductive2.reach21_6_2
#print axioms FermatInductive2.reach21_6_3
#print axioms FermatInductive2.reach21_6_4
#print axioms FermatInductive2.reach21_6_5
#print axioms FermatInductive2.reach21_6_6
#print axioms FermatInductive2.reach21_6_7
#print axioms FermatInductive2.reach21_6_8
#print axioms FermatInductive2.reach21_6_9
#print axioms FermatInductive2.reach21_6_10
#print axioms FermatInductive2.reach21_6_11
#print axioms FermatInductive2.reach21_6_12
#print axioms FermatInductive2.reach21_6_13
#print axioms FermatInductive2.reach21_6_14
#print axioms FermatInductive2.reach21_6_15
#print axioms FermatInductive2.reach21_6_16
#print axioms FermatInductive2.reach21_6_17
#print axioms FermatInductive2.reach21_6_18
#print axioms FermatInductive2.reach21_6_19
#print axioms FermatInductive2.reach21_6_20
