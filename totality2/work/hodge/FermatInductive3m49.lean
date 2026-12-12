/-
  hodge/FermatInductive3.lean — T41 cycle 110: inductive structure with the Aoki–Shioda standard characters
  as extra base (Hodge for every m: hodge/StdGeneral) covers every Hodge character of X_m^4 for the prime
  square m = 49 (split by smallest entry, rfl on Kamiak). Cycle half of both operations cited.
-/
import hodge.Fermat32Open

namespace FermatInductive3m49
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
theorem reach49_1 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 1 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_2 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_3 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 3 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_4 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_5 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 5 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_6 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 6 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_7 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 7 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_8 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 8 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_9 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 9 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_10 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 10 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_11 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 11 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_12 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 12 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_13 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 13 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_14 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 14 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_15 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 15 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_16 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 16 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_17 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 17 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_18 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 18 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_19 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 19 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_20 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 20 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_21 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 21 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_22 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 22 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_23 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 23 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_24 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 24 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_25 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 25 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_26 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 26 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_27 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 27 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_28 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 28 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_29 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 29 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_30 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 30 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_31 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 31 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_32 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 32 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_33 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 33 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_34 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 34 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_35 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 35 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_36 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 36 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_37 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 37 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_38 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 38 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_39 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 39 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_40 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 40 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_41 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 41 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_42 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 42 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_43 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 43 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_44 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 44 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_45 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 45 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_46 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 46 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_47 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 47 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach49_48 : allReachFrom 49 [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] 5 48 = true := rfl

end FermatInductive3m49

#print axioms FermatInductive3m49.reach49_1
#print axioms FermatInductive3m49.reach49_2
#print axioms FermatInductive3m49.reach49_3
#print axioms FermatInductive3m49.reach49_4
#print axioms FermatInductive3m49.reach49_5
#print axioms FermatInductive3m49.reach49_6
#print axioms FermatInductive3m49.reach49_7
#print axioms FermatInductive3m49.reach49_8
#print axioms FermatInductive3m49.reach49_9
#print axioms FermatInductive3m49.reach49_10
#print axioms FermatInductive3m49.reach49_11
#print axioms FermatInductive3m49.reach49_12
#print axioms FermatInductive3m49.reach49_13
#print axioms FermatInductive3m49.reach49_14
#print axioms FermatInductive3m49.reach49_15
#print axioms FermatInductive3m49.reach49_16
#print axioms FermatInductive3m49.reach49_17
#print axioms FermatInductive3m49.reach49_18
#print axioms FermatInductive3m49.reach49_19
#print axioms FermatInductive3m49.reach49_20
#print axioms FermatInductive3m49.reach49_21
#print axioms FermatInductive3m49.reach49_22
#print axioms FermatInductive3m49.reach49_23
#print axioms FermatInductive3m49.reach49_24
#print axioms FermatInductive3m49.reach49_25
#print axioms FermatInductive3m49.reach49_26
#print axioms FermatInductive3m49.reach49_27
#print axioms FermatInductive3m49.reach49_28
#print axioms FermatInductive3m49.reach49_29
#print axioms FermatInductive3m49.reach49_30
#print axioms FermatInductive3m49.reach49_31
#print axioms FermatInductive3m49.reach49_32
#print axioms FermatInductive3m49.reach49_33
#print axioms FermatInductive3m49.reach49_34
#print axioms FermatInductive3m49.reach49_35
#print axioms FermatInductive3m49.reach49_36
#print axioms FermatInductive3m49.reach49_37
#print axioms FermatInductive3m49.reach49_38
#print axioms FermatInductive3m49.reach49_39
#print axioms FermatInductive3m49.reach49_40
#print axioms FermatInductive3m49.reach49_41
#print axioms FermatInductive3m49.reach49_42
#print axioms FermatInductive3m49.reach49_43
#print axioms FermatInductive3m49.reach49_44
#print axioms FermatInductive3m49.reach49_45
#print axioms FermatInductive3m49.reach49_46
#print axioms FermatInductive3m49.reach49_47
#print axioms FermatInductive3m49.reach49_48
