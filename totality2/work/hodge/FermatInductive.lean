/-
  hodge/FermatInductive.lean — T41 cycle 58: Shioda's inductive structure, with a connecting character,
  reaches every Hodge character of X_m^n for m = 12, 14 (n ≤ 6) from surfaces.

  Inductive structure (Shioda 1979): X_m^r × X_m^s ⇢ X_m^{r+s}; a character c = A ⊔ B of X^{r+s} comes from
  (A, −s) on X^r and (B, s) on X^s, s = ΣA mod m ≠ 0 (or s = 0: plain product). If both pieces are
  Hodge and algebraic, so is c. Base: length ≤ 4 (points, curves, surfaces: Lefschetz (1,1)).
    reach      Bool closure (fuel = length), checked by rfl
    e14_split  (1,1,9,9,11,11) = [1,9,11 | 7] ⊔ [1,9,11 | 7], and (1,9,11,7) is Hodge on X_14^2
    reach12_L_a, reach14_L_a   every Hodge character of length L = 6, 8 with smallest entry a is reached
  This corrects cycle 55: the m = 14 exceptional characters are indecomposable as products, but are
  reached with a connecting character (Fermat14Exc stays true as stated).
-/
import hodge.FermatGens

namespace FermatInductive
open FermatGens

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

theorem e14_split : hodgeB 14 [1, 3, 5, 9, 11, 13] [1, 9, 11, 7] = true ∧
    lsumN [1, 9, 11] % 14 = 7 := ⟨rfl, rfl⟩
theorem e14_reach : reach 14 [1, 3, 5, 9, 11, 13] 6 [1, 1, 9, 9, 11, 11] = true ∧
    reach 14 [1, 3, 5, 9, 11, 13] 6 [3, 3, 5, 5, 13, 13] = true := ⟨rfl, rfl⟩

def allReachFrom (m : Nat) (U : List Nat) (L a : Nat) : Bool :=
  (multis m L a).all (fun c => !(hodgeB m U (a :: c)) || reach m U (L + 1) (a :: c))

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_6_1 : allReachFrom 12 [1, 5, 7, 11] 5 1 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_6_2 : allReachFrom 12 [1, 5, 7, 11] 5 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_6_3 : allReachFrom 12 [1, 5, 7, 11] 5 3 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_6_4 : allReachFrom 12 [1, 5, 7, 11] 5 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_6_5 : allReachFrom 12 [1, 5, 7, 11] 5 5 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_6_6 : allReachFrom 12 [1, 5, 7, 11] 5 6 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_6_7 : allReachFrom 12 [1, 5, 7, 11] 5 7 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_6_8 : allReachFrom 12 [1, 5, 7, 11] 5 8 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_6_9 : allReachFrom 12 [1, 5, 7, 11] 5 9 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_6_10 : allReachFrom 12 [1, 5, 7, 11] 5 10 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_6_11 : allReachFrom 12 [1, 5, 7, 11] 5 11 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_8_1 : allReachFrom 12 [1, 5, 7, 11] 7 1 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_8_2 : allReachFrom 12 [1, 5, 7, 11] 7 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_8_3 : allReachFrom 12 [1, 5, 7, 11] 7 3 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_8_4 : allReachFrom 12 [1, 5, 7, 11] 7 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_8_5 : allReachFrom 12 [1, 5, 7, 11] 7 5 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_8_6 : allReachFrom 12 [1, 5, 7, 11] 7 6 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_8_7 : allReachFrom 12 [1, 5, 7, 11] 7 7 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_8_8 : allReachFrom 12 [1, 5, 7, 11] 7 8 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_8_9 : allReachFrom 12 [1, 5, 7, 11] 7 9 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_8_10 : allReachFrom 12 [1, 5, 7, 11] 7 10 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach12_8_11 : allReachFrom 12 [1, 5, 7, 11] 7 11 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_1 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 1 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_2 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_3 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 3 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_4 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_5 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 5 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_6 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 6 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_7 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 7 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_8 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 8 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_9 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 9 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_10 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 10 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_11 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 11 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_12 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 12 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_6_13 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 5 13 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_1 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 1 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_2 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_3 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 3 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_4 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_5 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 5 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_6 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 6 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_7 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 7 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_8 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 8 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_9 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 9 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_10 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 10 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_11 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 11 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_12 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 12 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem reach14_8_13 : allReachFrom 14 [1, 3, 5, 9, 11, 13] 7 13 = true := rfl

end FermatInductive

#print axioms FermatInductive.e14_split
#print axioms FermatInductive.e14_reach
#print axioms FermatInductive.reach12_6_1
#print axioms FermatInductive.reach12_6_2
#print axioms FermatInductive.reach12_6_3
#print axioms FermatInductive.reach12_6_4
#print axioms FermatInductive.reach12_6_5
#print axioms FermatInductive.reach12_6_6
#print axioms FermatInductive.reach12_6_7
#print axioms FermatInductive.reach12_6_8
#print axioms FermatInductive.reach12_6_9
#print axioms FermatInductive.reach12_6_10
#print axioms FermatInductive.reach12_6_11
#print axioms FermatInductive.reach12_8_1
#print axioms FermatInductive.reach12_8_2
#print axioms FermatInductive.reach12_8_3
#print axioms FermatInductive.reach12_8_4
#print axioms FermatInductive.reach12_8_5
#print axioms FermatInductive.reach12_8_6
#print axioms FermatInductive.reach12_8_7
#print axioms FermatInductive.reach12_8_8
#print axioms FermatInductive.reach12_8_9
#print axioms FermatInductive.reach12_8_10
#print axioms FermatInductive.reach12_8_11
#print axioms FermatInductive.reach14_6_1
#print axioms FermatInductive.reach14_6_2
#print axioms FermatInductive.reach14_6_3
#print axioms FermatInductive.reach14_6_4
#print axioms FermatInductive.reach14_6_5
#print axioms FermatInductive.reach14_6_6
#print axioms FermatInductive.reach14_6_7
#print axioms FermatInductive.reach14_6_8
#print axioms FermatInductive.reach14_6_9
#print axioms FermatInductive.reach14_6_10
#print axioms FermatInductive.reach14_6_11
#print axioms FermatInductive.reach14_6_12
#print axioms FermatInductive.reach14_6_13
#print axioms FermatInductive.reach14_8_1
#print axioms FermatInductive.reach14_8_2
#print axioms FermatInductive.reach14_8_3
#print axioms FermatInductive.reach14_8_4
#print axioms FermatInductive.reach14_8_5
#print axioms FermatInductive.reach14_8_6
#print axioms FermatInductive.reach14_8_7
#print axioms FermatInductive.reach14_8_8
#print axioms FermatInductive.reach14_8_9
#print axioms FermatInductive.reach14_8_10
#print axioms FermatInductive.reach14_8_11
#print axioms FermatInductive.reach14_8_12
#print axioms FermatInductive.reach14_8_13
