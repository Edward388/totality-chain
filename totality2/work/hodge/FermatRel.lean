/-
  hodge/FermatRel.lean — T41 cycle 28: for m = 9, 10, 12, 14, 15, 16 and every unit t, every Hodge
  character of X_m^n (every n) satisfies the equation of row t of the Hodge system,
      Σ_v (2⟨tv⟩ − m)⁺ #v = Σ_v (2⟨tv⟩ − m)⁻ #v ,
  proved by Fermat6.extract_lin with the certificate ℓ = −e_t (generated, checked by rfl). Together
  these are all the linear conditions on the count vector (the Hodge system itself); the symmetric
  (paired) counts satisfy them, and the remaining kernel is what further cycles (standard characters,
  Aoki's cycles) must fill.
-/
import hodge.Fermat8

namespace FermatRel
open FTAChain FrobChain FermatPrime FermatFull Fermat6 Fermat8

def certG (m : Nat) (l : List Int) (u v : Nat → Nat) : Bool :=
  allBelow (fun c =>
    Nat.beq (S1 (units m) (fun t => pos (nthD l (t - 1))) (fun t => negp (nthD l (t - 1))) (qf m) (rf m) c + u c)
      (S1 (units m) (fun t => pos (nthD l (t - 1))) (fun t => negp (nthD l (t - 1))) (rf m) (qf m) c + v c)) (m - 1)

theorem hxG (m : Nat) (a : List Nat) (hin : AllIn (m - 1) a) (h : HodgeList m a) :
    ∀ t, t ∈ units m → dot (m - 1) (qf m t) (fun c => cnt (c + 1) a) = dot (m - 1) (rf m t) (fun c => cnt (c + 1) a) := by
  intro t ht
  have e := h t ht
  rw [regroup (m - 1) _ a hin, regroup (m - 1) _ a hin] at e
  unfold dot
  rw [sum_ext _ _ _ (fun c _ => nmul_comm (qf m t c) (cnt (c + 1) a)),
    sum_ext _ _ _ (fun c _ => nmul_comm (rf m t c) (cnt (c + 1) a))]
  exact e

def u9_1 (c : Nat) : Nat := match c with
  | 4 => 1
  | 5 => 3
  | 6 => 5
  | 7 => 7
  | _ => 0
def v9_1 (c : Nat) : Nat := match c with
  | 0 => 7
  | 1 => 5
  | 2 => 3
  | 3 => 1
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert9_1 : certG 9 [-1, 0, 0, 0, 0, 0, 0, 0] u9_1 v9_1 = true := rfl

/-- X_9^n, row t = 1: 1#5 + 3#6 + 5#7 + 7#8 = 7#1 + 5#2 + 3#3 + 1#4. -/
theorem rel9_1 (a : List Nat) (hin : AllIn 8 a) (h : HodgeList 9 a) :
    dot 8 u9_1 (fun c => cnt (c + 1) a) = dot 8 v9_1 (fun c => cnt (c + 1) a) :=
  extract_lin 8 _ _ u9_1 v9_1 _ (fun c hc => beq_eq (all_range _ 8 cert9_1 c hc))
    (combine1 8 (qf 9) (rf 9) _ _ _ (units 9) (hxG 9 a hin h))

def u9_2 (c : Nat) : Nat := match c with
  | 2 => 3
  | 3 => 7
  | 6 => 1
  | 7 => 5
  | _ => 0
def v9_2 (c : Nat) : Nat := match c with
  | 0 => 5
  | 1 => 1
  | 4 => 7
  | 5 => 3
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert9_2 : certG 9 [0, -1, 0, 0, 0, 0, 0, 0] u9_2 v9_2 = true := rfl

/-- X_9^n, row t = 2: 3#3 + 7#4 + 1#7 + 5#8 = 5#1 + 1#2 + 7#5 + 3#6. -/
theorem rel9_2 (a : List Nat) (hin : AllIn 8 a) (h : HodgeList 9 a) :
    dot 8 u9_2 (fun c => cnt (c + 1) a) = dot 8 v9_2 (fun c => cnt (c + 1) a) :=
  extract_lin 8 _ _ u9_2 v9_2 _ (fun c hc => beq_eq (all_range _ 8 cert9_2 c hc))
    (combine1 8 (qf 9) (rf 9) _ _ _ (units 9) (hxG 9 a hin h))

def u9_4 (c : Nat) : Nat := match c with
  | 1 => 7
  | 3 => 5
  | 5 => 3
  | 7 => 1
  | _ => 0
def v9_4 (c : Nat) : Nat := match c with
  | 0 => 1
  | 2 => 3
  | 4 => 5
  | 6 => 7
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert9_4 : certG 9 [0, 0, 0, -1, 0, 0, 0, 0] u9_4 v9_4 = true := rfl

/-- X_9^n, row t = 4: 7#2 + 5#4 + 3#6 + 1#8 = 1#1 + 3#3 + 5#5 + 7#7. -/
theorem rel9_4 (a : List Nat) (hin : AllIn 8 a) (h : HodgeList 9 a) :
    dot 8 u9_4 (fun c => cnt (c + 1) a) = dot 8 v9_4 (fun c => cnt (c + 1) a) :=
  extract_lin 8 _ _ u9_4 v9_4 _ (fun c hc => beq_eq (all_range _ 8 cert9_4 c hc))
    (combine1 8 (qf 9) (rf 9) _ _ _ (units 9) (hxG 9 a hin h))

def u9_5 (c : Nat) : Nat := match c with
  | 0 => 1
  | 2 => 3
  | 4 => 5
  | 6 => 7
  | _ => 0
def v9_5 (c : Nat) : Nat := match c with
  | 1 => 7
  | 3 => 5
  | 5 => 3
  | 7 => 1
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert9_5 : certG 9 [0, 0, 0, 0, -1, 0, 0, 0] u9_5 v9_5 = true := rfl

/-- X_9^n, row t = 5: 1#1 + 3#3 + 5#5 + 7#7 = 7#2 + 5#4 + 3#6 + 1#8. -/
theorem rel9_5 (a : List Nat) (hin : AllIn 8 a) (h : HodgeList 9 a) :
    dot 8 u9_5 (fun c => cnt (c + 1) a) = dot 8 v9_5 (fun c => cnt (c + 1) a) :=
  extract_lin 8 _ _ u9_5 v9_5 _ (fun c hc => beq_eq (all_range _ 8 cert9_5 c hc))
    (combine1 8 (qf 9) (rf 9) _ _ _ (units 9) (hxG 9 a hin h))

def u9_7 (c : Nat) : Nat := match c with
  | 0 => 5
  | 1 => 1
  | 4 => 7
  | 5 => 3
  | _ => 0
def v9_7 (c : Nat) : Nat := match c with
  | 2 => 3
  | 3 => 7
  | 6 => 1
  | 7 => 5
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert9_7 : certG 9 [0, 0, 0, 0, 0, 0, -1, 0] u9_7 v9_7 = true := rfl

/-- X_9^n, row t = 7: 5#1 + 1#2 + 7#5 + 3#6 = 3#3 + 7#4 + 1#7 + 5#8. -/
theorem rel9_7 (a : List Nat) (hin : AllIn 8 a) (h : HodgeList 9 a) :
    dot 8 u9_7 (fun c => cnt (c + 1) a) = dot 8 v9_7 (fun c => cnt (c + 1) a) :=
  extract_lin 8 _ _ u9_7 v9_7 _ (fun c hc => beq_eq (all_range _ 8 cert9_7 c hc))
    (combine1 8 (qf 9) (rf 9) _ _ _ (units 9) (hxG 9 a hin h))

def u9_8 (c : Nat) : Nat := match c with
  | 0 => 7
  | 1 => 5
  | 2 => 3
  | 3 => 1
  | _ => 0
def v9_8 (c : Nat) : Nat := match c with
  | 4 => 1
  | 5 => 3
  | 6 => 5
  | 7 => 7
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert9_8 : certG 9 [0, 0, 0, 0, 0, 0, 0, -1] u9_8 v9_8 = true := rfl

/-- X_9^n, row t = 8: 7#1 + 5#2 + 3#3 + 1#4 = 1#5 + 3#6 + 5#7 + 7#8. -/
theorem rel9_8 (a : List Nat) (hin : AllIn 8 a) (h : HodgeList 9 a) :
    dot 8 u9_8 (fun c => cnt (c + 1) a) = dot 8 v9_8 (fun c => cnt (c + 1) a) :=
  extract_lin 8 _ _ u9_8 v9_8 _ (fun c hc => beq_eq (all_range _ 8 cert9_8 c hc))
    (combine1 8 (qf 9) (rf 9) _ _ _ (units 9) (hxG 9 a hin h))

def u10_1 (c : Nat) : Nat := match c with
  | 5 => 2
  | 6 => 4
  | 7 => 6
  | 8 => 8
  | _ => 0
def v10_1 (c : Nat) : Nat := match c with
  | 0 => 8
  | 1 => 6
  | 2 => 4
  | 3 => 2
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert10_1 : certG 10 [-1, 0, 0, 0, 0, 0, 0, 0, 0] u10_1 v10_1 = true := rfl

/-- X_10^n, row t = 1: 2#6 + 4#7 + 6#8 + 8#9 = 8#1 + 6#2 + 4#3 + 2#4. -/
theorem rel10_1 (a : List Nat) (hin : AllIn 9 a) (h : HodgeList 10 a) :
    dot 9 u10_1 (fun c => cnt (c + 1) a) = dot 9 v10_1 (fun c => cnt (c + 1) a) :=
  extract_lin 9 _ _ u10_1 v10_1 _ (fun c hc => beq_eq (all_range _ 9 cert10_1 c hc))
    (combine1 9 (qf 10) (rf 10) _ _ _ (units 10) (hxG 10 a hin h))

def u10_3 (c : Nat) : Nat := match c with
  | 1 => 2
  | 2 => 8
  | 5 => 6
  | 8 => 4
  | _ => 0
def v10_3 (c : Nat) : Nat := match c with
  | 0 => 4
  | 3 => 6
  | 6 => 8
  | 7 => 2
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert10_3 : certG 10 [0, 0, -1, 0, 0, 0, 0, 0, 0] u10_3 v10_3 = true := rfl

/-- X_10^n, row t = 3: 2#2 + 8#3 + 6#6 + 4#9 = 4#1 + 6#4 + 8#7 + 2#8. -/
theorem rel10_3 (a : List Nat) (hin : AllIn 9 a) (h : HodgeList 10 a) :
    dot 9 u10_3 (fun c => cnt (c + 1) a) = dot 9 v10_3 (fun c => cnt (c + 1) a) :=
  extract_lin 9 _ _ u10_3 v10_3 _ (fun c hc => beq_eq (all_range _ 9 cert10_3 c hc))
    (combine1 9 (qf 10) (rf 10) _ _ _ (units 10) (hxG 10 a hin h))

def u10_7 (c : Nat) : Nat := match c with
  | 0 => 4
  | 3 => 6
  | 6 => 8
  | 7 => 2
  | _ => 0
def v10_7 (c : Nat) : Nat := match c with
  | 1 => 2
  | 2 => 8
  | 5 => 6
  | 8 => 4
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert10_7 : certG 10 [0, 0, 0, 0, 0, 0, -1, 0, 0] u10_7 v10_7 = true := rfl

/-- X_10^n, row t = 7: 4#1 + 6#4 + 8#7 + 2#8 = 2#2 + 8#3 + 6#6 + 4#9. -/
theorem rel10_7 (a : List Nat) (hin : AllIn 9 a) (h : HodgeList 10 a) :
    dot 9 u10_7 (fun c => cnt (c + 1) a) = dot 9 v10_7 (fun c => cnt (c + 1) a) :=
  extract_lin 9 _ _ u10_7 v10_7 _ (fun c hc => beq_eq (all_range _ 9 cert10_7 c hc))
    (combine1 9 (qf 10) (rf 10) _ _ _ (units 10) (hxG 10 a hin h))

def u10_9 (c : Nat) : Nat := match c with
  | 0 => 8
  | 1 => 6
  | 2 => 4
  | 3 => 2
  | _ => 0
def v10_9 (c : Nat) : Nat := match c with
  | 5 => 2
  | 6 => 4
  | 7 => 6
  | 8 => 8
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert10_9 : certG 10 [0, 0, 0, 0, 0, 0, 0, 0, -1] u10_9 v10_9 = true := rfl

/-- X_10^n, row t = 9: 8#1 + 6#2 + 4#3 + 2#4 = 2#6 + 4#7 + 6#8 + 8#9. -/
theorem rel10_9 (a : List Nat) (hin : AllIn 9 a) (h : HodgeList 10 a) :
    dot 9 u10_9 (fun c => cnt (c + 1) a) = dot 9 v10_9 (fun c => cnt (c + 1) a) :=
  extract_lin 9 _ _ u10_9 v10_9 _ (fun c hc => beq_eq (all_range _ 9 cert10_9 c hc))
    (combine1 9 (qf 10) (rf 10) _ _ _ (units 10) (hxG 10 a hin h))

def u12_1 (c : Nat) : Nat := match c with
  | 6 => 2
  | 7 => 4
  | 8 => 6
  | 9 => 8
  | 10 => 10
  | _ => 0
def v12_1 (c : Nat) : Nat := match c with
  | 0 => 10
  | 1 => 8
  | 2 => 6
  | 3 => 4
  | 4 => 2
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert12_1 : certG 12 [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] u12_1 v12_1 = true := rfl

/-- X_12^n, row t = 1: 2#7 + 4#8 + 6#9 + 8#10 + 10#11 = 10#1 + 8#2 + 6#3 + 4#4 + 2#5. -/
theorem rel12_1 (a : List Nat) (hin : AllIn 11 a) (h : HodgeList 12 a) :
    dot 11 u12_1 (fun c => cnt (c + 1) a) = dot 11 v12_1 (fun c => cnt (c + 1) a) :=
  extract_lin 11 _ _ u12_1 v12_1 _ (fun c hc => beq_eq (all_range _ 11 cert12_1 c hc))
    (combine1 11 (qf 12) (rf 12) _ _ _ (units 12) (hxG 12 a hin h))

def u12_5 (c : Nat) : Nat := match c with
  | 1 => 8
  | 3 => 4
  | 6 => 10
  | 8 => 6
  | 10 => 2
  | _ => 0
def v12_5 (c : Nat) : Nat := match c with
  | 0 => 2
  | 2 => 6
  | 4 => 10
  | 7 => 4
  | 9 => 8
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert12_5 : certG 12 [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] u12_5 v12_5 = true := rfl

/-- X_12^n, row t = 5: 8#2 + 4#4 + 10#7 + 6#9 + 2#11 = 2#1 + 6#3 + 10#5 + 4#8 + 8#10. -/
theorem rel12_5 (a : List Nat) (hin : AllIn 11 a) (h : HodgeList 12 a) :
    dot 11 u12_5 (fun c => cnt (c + 1) a) = dot 11 v12_5 (fun c => cnt (c + 1) a) :=
  extract_lin 11 _ _ u12_5 v12_5 _ (fun c hc => beq_eq (all_range _ 11 cert12_5 c hc))
    (combine1 11 (qf 12) (rf 12) _ _ _ (units 12) (hxG 12 a hin h))

def u12_7 (c : Nat) : Nat := match c with
  | 0 => 2
  | 2 => 6
  | 4 => 10
  | 7 => 4
  | 9 => 8
  | _ => 0
def v12_7 (c : Nat) : Nat := match c with
  | 1 => 8
  | 3 => 4
  | 6 => 10
  | 8 => 6
  | 10 => 2
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert12_7 : certG 12 [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] u12_7 v12_7 = true := rfl

/-- X_12^n, row t = 7: 2#1 + 6#3 + 10#5 + 4#8 + 8#10 = 8#2 + 4#4 + 10#7 + 6#9 + 2#11. -/
theorem rel12_7 (a : List Nat) (hin : AllIn 11 a) (h : HodgeList 12 a) :
    dot 11 u12_7 (fun c => cnt (c + 1) a) = dot 11 v12_7 (fun c => cnt (c + 1) a) :=
  extract_lin 11 _ _ u12_7 v12_7 _ (fun c hc => beq_eq (all_range _ 11 cert12_7 c hc))
    (combine1 11 (qf 12) (rf 12) _ _ _ (units 12) (hxG 12 a hin h))

def u12_11 (c : Nat) : Nat := match c with
  | 0 => 10
  | 1 => 8
  | 2 => 6
  | 3 => 4
  | 4 => 2
  | _ => 0
def v12_11 (c : Nat) : Nat := match c with
  | 6 => 2
  | 7 => 4
  | 8 => 6
  | 9 => 8
  | 10 => 10
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert12_11 : certG 12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] u12_11 v12_11 = true := rfl

/-- X_12^n, row t = 11: 10#1 + 8#2 + 6#3 + 4#4 + 2#5 = 2#7 + 4#8 + 6#9 + 8#10 + 10#11. -/
theorem rel12_11 (a : List Nat) (hin : AllIn 11 a) (h : HodgeList 12 a) :
    dot 11 u12_11 (fun c => cnt (c + 1) a) = dot 11 v12_11 (fun c => cnt (c + 1) a) :=
  extract_lin 11 _ _ u12_11 v12_11 _ (fun c hc => beq_eq (all_range _ 11 cert12_11 c hc))
    (combine1 11 (qf 12) (rf 12) _ _ _ (units 12) (hxG 12 a hin h))

def u14_1 (c : Nat) : Nat := match c with
  | 7 => 2
  | 8 => 4
  | 9 => 6
  | 10 => 8
  | 11 => 10
  | 12 => 12
  | _ => 0
def v14_1 (c : Nat) : Nat := match c with
  | 0 => 12
  | 1 => 10
  | 2 => 8
  | 3 => 6
  | 4 => 4
  | 5 => 2
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert14_1 : certG 14 [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] u14_1 v14_1 = true := rfl

/-- X_14^n, row t = 1: 2#8 + 4#9 + 6#10 + 8#11 + 10#12 + 12#13 = 12#1 + 10#2 + 8#3 + 6#4 + 4#5 + 2#6. -/
theorem rel14_1 (a : List Nat) (hin : AllIn 13 a) (h : HodgeList 14 a) :
    dot 13 u14_1 (fun c => cnt (c + 1) a) = dot 13 v14_1 (fun c => cnt (c + 1) a) :=
  extract_lin 13 _ _ u14_1 v14_1 _ (fun c hc => beq_eq (all_range _ 13 cert14_1 c hc))
    (combine1 13 (qf 14) (rf 14) _ _ _ (units 14) (hxG 14 a hin h))

def u14_3 (c : Nat) : Nat := match c with
  | 2 => 4
  | 3 => 10
  | 7 => 6
  | 8 => 12
  | 11 => 2
  | 12 => 8
  | _ => 0
def v14_3 (c : Nat) : Nat := match c with
  | 0 => 8
  | 1 => 2
  | 4 => 12
  | 5 => 6
  | 9 => 10
  | 10 => 4
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert14_3 : certG 14 [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] u14_3 v14_3 = true := rfl

/-- X_14^n, row t = 3: 4#3 + 10#4 + 6#8 + 12#9 + 2#12 + 8#13 = 8#1 + 2#2 + 12#5 + 6#6 + 10#10 + 4#11. -/
theorem rel14_3 (a : List Nat) (hin : AllIn 13 a) (h : HodgeList 14 a) :
    dot 13 u14_3 (fun c => cnt (c + 1) a) = dot 13 v14_3 (fun c => cnt (c + 1) a) :=
  extract_lin 13 _ _ u14_3 v14_3 _ (fun c hc => beq_eq (all_range _ 13 cert14_3 c hc))
    (combine1 13 (qf 14) (rf 14) _ _ _ (units 14) (hxG 14 a hin h))

def u14_5 (c : Nat) : Nat := match c with
  | 1 => 6
  | 4 => 8
  | 7 => 10
  | 9 => 2
  | 10 => 12
  | 12 => 4
  | _ => 0
def v14_5 (c : Nat) : Nat := match c with
  | 0 => 4
  | 2 => 12
  | 3 => 2
  | 5 => 10
  | 8 => 8
  | 11 => 6
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert14_5 : certG 14 [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0] u14_5 v14_5 = true := rfl

/-- X_14^n, row t = 5: 6#2 + 8#5 + 10#8 + 2#10 + 12#11 + 4#13 = 4#1 + 12#3 + 2#4 + 10#6 + 8#9 + 6#12. -/
theorem rel14_5 (a : List Nat) (hin : AllIn 13 a) (h : HodgeList 14 a) :
    dot 13 u14_5 (fun c => cnt (c + 1) a) = dot 13 v14_5 (fun c => cnt (c + 1) a) :=
  extract_lin 13 _ _ u14_5 v14_5 _ (fun c hc => beq_eq (all_range _ 13 cert14_5 c hc))
    (combine1 13 (qf 14) (rf 14) _ _ _ (units 14) (hxG 14 a hin h))

def u14_9 (c : Nat) : Nat := match c with
  | 0 => 4
  | 2 => 12
  | 3 => 2
  | 5 => 10
  | 8 => 8
  | 11 => 6
  | _ => 0
def v14_9 (c : Nat) : Nat := match c with
  | 1 => 6
  | 4 => 8
  | 7 => 10
  | 9 => 2
  | 10 => 12
  | 12 => 4
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert14_9 : certG 14 [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] u14_9 v14_9 = true := rfl

/-- X_14^n, row t = 9: 4#1 + 12#3 + 2#4 + 10#6 + 8#9 + 6#12 = 6#2 + 8#5 + 10#8 + 2#10 + 12#11 + 4#13. -/
theorem rel14_9 (a : List Nat) (hin : AllIn 13 a) (h : HodgeList 14 a) :
    dot 13 u14_9 (fun c => cnt (c + 1) a) = dot 13 v14_9 (fun c => cnt (c + 1) a) :=
  extract_lin 13 _ _ u14_9 v14_9 _ (fun c hc => beq_eq (all_range _ 13 cert14_9 c hc))
    (combine1 13 (qf 14) (rf 14) _ _ _ (units 14) (hxG 14 a hin h))

def u14_11 (c : Nat) : Nat := match c with
  | 0 => 8
  | 1 => 2
  | 4 => 12
  | 5 => 6
  | 9 => 10
  | 10 => 4
  | _ => 0
def v14_11 (c : Nat) : Nat := match c with
  | 2 => 4
  | 3 => 10
  | 7 => 6
  | 8 => 12
  | 11 => 2
  | 12 => 8
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert14_11 : certG 14 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0] u14_11 v14_11 = true := rfl

/-- X_14^n, row t = 11: 8#1 + 2#2 + 12#5 + 6#6 + 10#10 + 4#11 = 4#3 + 10#4 + 6#8 + 12#9 + 2#12 + 8#13. -/
theorem rel14_11 (a : List Nat) (hin : AllIn 13 a) (h : HodgeList 14 a) :
    dot 13 u14_11 (fun c => cnt (c + 1) a) = dot 13 v14_11 (fun c => cnt (c + 1) a) :=
  extract_lin 13 _ _ u14_11 v14_11 _ (fun c hc => beq_eq (all_range _ 13 cert14_11 c hc))
    (combine1 13 (qf 14) (rf 14) _ _ _ (units 14) (hxG 14 a hin h))

def u14_13 (c : Nat) : Nat := match c with
  | 0 => 12
  | 1 => 10
  | 2 => 8
  | 3 => 6
  | 4 => 4
  | 5 => 2
  | _ => 0
def v14_13 (c : Nat) : Nat := match c with
  | 7 => 2
  | 8 => 4
  | 9 => 6
  | 10 => 8
  | 11 => 10
  | 12 => 12
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert14_13 : certG 14 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] u14_13 v14_13 = true := rfl

/-- X_14^n, row t = 13: 12#1 + 10#2 + 8#3 + 6#4 + 4#5 + 2#6 = 2#8 + 4#9 + 6#10 + 8#11 + 10#12 + 12#13. -/
theorem rel14_13 (a : List Nat) (hin : AllIn 13 a) (h : HodgeList 14 a) :
    dot 13 u14_13 (fun c => cnt (c + 1) a) = dot 13 v14_13 (fun c => cnt (c + 1) a) :=
  extract_lin 13 _ _ u14_13 v14_13 _ (fun c hc => beq_eq (all_range _ 13 cert14_13 c hc))
    (combine1 13 (qf 14) (rf 14) _ _ _ (units 14) (hxG 14 a hin h))

def u15_1 (c : Nat) : Nat := match c with
  | 7 => 1
  | 8 => 3
  | 9 => 5
  | 10 => 7
  | 11 => 9
  | 12 => 11
  | 13 => 13
  | _ => 0
def v15_1 (c : Nat) : Nat := match c with
  | 0 => 13
  | 1 => 11
  | 2 => 9
  | 3 => 7
  | 4 => 5
  | 5 => 3
  | 6 => 1
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert15_1 : certG 15 [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] u15_1 v15_1 = true := rfl

/-- X_15^n, row t = 1: 1#8 + 3#9 + 5#10 + 7#11 + 9#12 + 11#13 + 13#14 = 13#1 + 11#2 + 9#3 + 7#4 + 5#5 + 3#6 + 1#7. -/
theorem rel15_1 (a : List Nat) (hin : AllIn 14 a) (h : HodgeList 15 a) :
    dot 14 u15_1 (fun c => cnt (c + 1) a) = dot 14 v15_1 (fun c => cnt (c + 1) a) :=
  extract_lin 14 _ _ u15_1 v15_1 _ (fun c hc => beq_eq (all_range _ 14 cert15_1 c hc))
    (combine1 14 (qf 15) (rf 15) _ _ _ (units 15) (hxG 15 a hin h))

def u15_2 (c : Nat) : Nat := match c with
  | 3 => 1
  | 4 => 5
  | 5 => 9
  | 6 => 13
  | 11 => 3
  | 12 => 7
  | 13 => 11
  | _ => 0
def v15_2 (c : Nat) : Nat := match c with
  | 0 => 11
  | 1 => 7
  | 2 => 3
  | 7 => 13
  | 8 => 9
  | 9 => 5
  | 10 => 1
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert15_2 : certG 15 [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] u15_2 v15_2 = true := rfl

/-- X_15^n, row t = 2: 1#4 + 5#5 + 9#6 + 13#7 + 3#12 + 7#13 + 11#14 = 11#1 + 7#2 + 3#3 + 13#8 + 9#9 + 5#10 + 1#11. -/
theorem rel15_2 (a : List Nat) (hin : AllIn 14 a) (h : HodgeList 15 a) :
    dot 14 u15_2 (fun c => cnt (c + 1) a) = dot 14 v15_2 (fun c => cnt (c + 1) a) :=
  extract_lin 14 _ _ u15_2 v15_2 _ (fun c hc => beq_eq (all_range _ 14 cert15_2 c hc))
    (combine1 14 (qf 15) (rf 15) _ _ _ (units 15) (hxG 15 a hin h))

def u15_4 (c : Nat) : Nat := match c with
  | 1 => 1
  | 2 => 9
  | 5 => 3
  | 6 => 11
  | 9 => 5
  | 10 => 13
  | 13 => 7
  | _ => 0
def v15_4 (c : Nat) : Nat := match c with
  | 0 => 7
  | 3 => 13
  | 4 => 5
  | 7 => 11
  | 8 => 3
  | 11 => 9
  | 12 => 1
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert15_4 : certG 15 [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] u15_4 v15_4 = true := rfl

/-- X_15^n, row t = 4: 1#2 + 9#3 + 3#6 + 11#7 + 5#10 + 13#11 + 7#14 = 7#1 + 13#4 + 5#5 + 11#8 + 3#9 + 9#12 + 1#13. -/
theorem rel15_4 (a : List Nat) (hin : AllIn 14 a) (h : HodgeList 15 a) :
    dot 14 u15_4 (fun c => cnt (c + 1) a) = dot 14 v15_4 (fun c => cnt (c + 1) a) :=
  extract_lin 14 _ _ u15_4 v15_4 _ (fun c hc => beq_eq (all_range _ 14 cert15_4 c hc))
    (combine1 14 (qf 15) (rf 15) _ _ _ (units 15) (hxG 15 a hin h))

def u15_7 (c : Nat) : Nat := match c with
  | 1 => 13
  | 3 => 11
  | 5 => 9
  | 7 => 7
  | 9 => 5
  | 11 => 3
  | 13 => 1
  | _ => 0
def v15_7 (c : Nat) : Nat := match c with
  | 0 => 1
  | 2 => 3
  | 4 => 5
  | 6 => 7
  | 8 => 9
  | 10 => 11
  | 12 => 13
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert15_7 : certG 15 [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0] u15_7 v15_7 = true := rfl

/-- X_15^n, row t = 7: 13#2 + 11#4 + 9#6 + 7#8 + 5#10 + 3#12 + 1#14 = 1#1 + 3#3 + 5#5 + 7#7 + 9#9 + 11#11 + 13#13. -/
theorem rel15_7 (a : List Nat) (hin : AllIn 14 a) (h : HodgeList 15 a) :
    dot 14 u15_7 (fun c => cnt (c + 1) a) = dot 14 v15_7 (fun c => cnt (c + 1) a) :=
  extract_lin 14 _ _ u15_7 v15_7 _ (fun c hc => beq_eq (all_range _ 14 cert15_7 c hc))
    (combine1 14 (qf 15) (rf 15) _ _ _ (units 15) (hxG 15 a hin h))

def u15_8 (c : Nat) : Nat := match c with
  | 0 => 1
  | 2 => 3
  | 4 => 5
  | 6 => 7
  | 8 => 9
  | 10 => 11
  | 12 => 13
  | _ => 0
def v15_8 (c : Nat) : Nat := match c with
  | 1 => 13
  | 3 => 11
  | 5 => 9
  | 7 => 7
  | 9 => 5
  | 11 => 3
  | 13 => 1
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert15_8 : certG 15 [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] u15_8 v15_8 = true := rfl

/-- X_15^n, row t = 8: 1#1 + 3#3 + 5#5 + 7#7 + 9#9 + 11#11 + 13#13 = 13#2 + 11#4 + 9#6 + 7#8 + 5#10 + 3#12 + 1#14. -/
theorem rel15_8 (a : List Nat) (hin : AllIn 14 a) (h : HodgeList 15 a) :
    dot 14 u15_8 (fun c => cnt (c + 1) a) = dot 14 v15_8 (fun c => cnt (c + 1) a) :=
  extract_lin 14 _ _ u15_8 v15_8 _ (fun c hc => beq_eq (all_range _ 14 cert15_8 c hc))
    (combine1 14 (qf 15) (rf 15) _ _ _ (units 15) (hxG 15 a hin h))

def u15_11 (c : Nat) : Nat := match c with
  | 0 => 7
  | 3 => 13
  | 4 => 5
  | 7 => 11
  | 8 => 3
  | 11 => 9
  | 12 => 1
  | _ => 0
def v15_11 (c : Nat) : Nat := match c with
  | 1 => 1
  | 2 => 9
  | 5 => 3
  | 6 => 11
  | 9 => 5
  | 10 => 13
  | 13 => 7
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert15_11 : certG 15 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0] u15_11 v15_11 = true := rfl

/-- X_15^n, row t = 11: 7#1 + 13#4 + 5#5 + 11#8 + 3#9 + 9#12 + 1#13 = 1#2 + 9#3 + 3#6 + 11#7 + 5#10 + 13#11 + 7#14. -/
theorem rel15_11 (a : List Nat) (hin : AllIn 14 a) (h : HodgeList 15 a) :
    dot 14 u15_11 (fun c => cnt (c + 1) a) = dot 14 v15_11 (fun c => cnt (c + 1) a) :=
  extract_lin 14 _ _ u15_11 v15_11 _ (fun c hc => beq_eq (all_range _ 14 cert15_11 c hc))
    (combine1 14 (qf 15) (rf 15) _ _ _ (units 15) (hxG 15 a hin h))

def u15_13 (c : Nat) : Nat := match c with
  | 0 => 11
  | 1 => 7
  | 2 => 3
  | 7 => 13
  | 8 => 9
  | 9 => 5
  | 10 => 1
  | _ => 0
def v15_13 (c : Nat) : Nat := match c with
  | 3 => 1
  | 4 => 5
  | 5 => 9
  | 6 => 13
  | 11 => 3
  | 12 => 7
  | 13 => 11
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert15_13 : certG 15 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0] u15_13 v15_13 = true := rfl

/-- X_15^n, row t = 13: 11#1 + 7#2 + 3#3 + 13#8 + 9#9 + 5#10 + 1#11 = 1#4 + 5#5 + 9#6 + 13#7 + 3#12 + 7#13 + 11#14. -/
theorem rel15_13 (a : List Nat) (hin : AllIn 14 a) (h : HodgeList 15 a) :
    dot 14 u15_13 (fun c => cnt (c + 1) a) = dot 14 v15_13 (fun c => cnt (c + 1) a) :=
  extract_lin 14 _ _ u15_13 v15_13 _ (fun c hc => beq_eq (all_range _ 14 cert15_13 c hc))
    (combine1 14 (qf 15) (rf 15) _ _ _ (units 15) (hxG 15 a hin h))

def u15_14 (c : Nat) : Nat := match c with
  | 0 => 13
  | 1 => 11
  | 2 => 9
  | 3 => 7
  | 4 => 5
  | 5 => 3
  | 6 => 1
  | _ => 0
def v15_14 (c : Nat) : Nat := match c with
  | 7 => 1
  | 8 => 3
  | 9 => 5
  | 10 => 7
  | 11 => 9
  | 12 => 11
  | 13 => 13
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert15_14 : certG 15 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] u15_14 v15_14 = true := rfl

/-- X_15^n, row t = 14: 13#1 + 11#2 + 9#3 + 7#4 + 5#5 + 3#6 + 1#7 = 1#8 + 3#9 + 5#10 + 7#11 + 9#12 + 11#13 + 13#14. -/
theorem rel15_14 (a : List Nat) (hin : AllIn 14 a) (h : HodgeList 15 a) :
    dot 14 u15_14 (fun c => cnt (c + 1) a) = dot 14 v15_14 (fun c => cnt (c + 1) a) :=
  extract_lin 14 _ _ u15_14 v15_14 _ (fun c hc => beq_eq (all_range _ 14 cert15_14 c hc))
    (combine1 14 (qf 15) (rf 15) _ _ _ (units 15) (hxG 15 a hin h))

def u16_1 (c : Nat) : Nat := match c with
  | 8 => 2
  | 9 => 4
  | 10 => 6
  | 11 => 8
  | 12 => 10
  | 13 => 12
  | 14 => 14
  | _ => 0
def v16_1 (c : Nat) : Nat := match c with
  | 0 => 14
  | 1 => 12
  | 2 => 10
  | 3 => 8
  | 4 => 6
  | 5 => 4
  | 6 => 2
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert16_1 : certG 16 [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] u16_1 v16_1 = true := rfl

/-- X_16^n, row t = 1: 2#9 + 4#10 + 6#11 + 8#12 + 10#13 + 12#14 + 14#15 = 14#1 + 12#2 + 10#3 + 8#4 + 6#5 + 4#6 + 2#7. -/
theorem rel16_1 (a : List Nat) (hin : AllIn 15 a) (h : HodgeList 16 a) :
    dot 15 u16_1 (fun c => cnt (c + 1) a) = dot 15 v16_1 (fun c => cnt (c + 1) a) :=
  extract_lin 15 _ _ u16_1 v16_1 _ (fun c hc => beq_eq (all_range _ 15 cert16_1 c hc))
    (combine1 15 (qf 16) (rf 16) _ _ _ (units 16) (hxG 16 a hin h))

def u16_3 (c : Nat) : Nat := match c with
  | 2 => 2
  | 3 => 8
  | 4 => 14
  | 8 => 6
  | 9 => 12
  | 13 => 4
  | 14 => 10
  | _ => 0
def v16_3 (c : Nat) : Nat := match c with
  | 0 => 10
  | 1 => 4
  | 5 => 12
  | 6 => 6
  | 10 => 14
  | 11 => 8
  | 12 => 2
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert16_3 : certG 16 [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] u16_3 v16_3 = true := rfl

/-- X_16^n, row t = 3: 2#3 + 8#4 + 14#5 + 6#9 + 12#10 + 4#14 + 10#15 = 10#1 + 4#2 + 12#6 + 6#7 + 14#11 + 8#12 + 2#13. -/
theorem rel16_3 (a : List Nat) (hin : AllIn 15 a) (h : HodgeList 16 a) :
    dot 15 u16_3 (fun c => cnt (c + 1) a) = dot 15 v16_3 (fun c => cnt (c + 1) a) :=
  extract_lin 15 _ _ u16_3 v16_3 _ (fun c hc => beq_eq (all_range _ 15 cert16_3 c hc))
    (combine1 15 (qf 16) (rf 16) _ _ _ (units 16) (hxG 16 a hin h))

def u16_5 (c : Nat) : Nat := match c with
  | 1 => 4
  | 2 => 14
  | 4 => 2
  | 5 => 12
  | 8 => 10
  | 11 => 8
  | 14 => 6
  | _ => 0
def v16_5 (c : Nat) : Nat := match c with
  | 0 => 6
  | 3 => 8
  | 6 => 10
  | 9 => 12
  | 10 => 2
  | 12 => 14
  | 13 => 4
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert16_5 : certG 16 [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] u16_5 v16_5 = true := rfl

/-- X_16^n, row t = 5: 4#2 + 14#3 + 2#5 + 12#6 + 10#9 + 8#12 + 6#15 = 6#1 + 8#4 + 10#7 + 12#10 + 2#11 + 14#13 + 4#14. -/
theorem rel16_5 (a : List Nat) (hin : AllIn 15 a) (h : HodgeList 16 a) :
    dot 15 u16_5 (fun c => cnt (c + 1) a) = dot 15 v16_5 (fun c => cnt (c + 1) a) :=
  extract_lin 15 _ _ u16_5 v16_5 _ (fun c hc => beq_eq (all_range _ 15 cert16_5 c hc))
    (combine1 15 (qf 16) (rf 16) _ _ _ (units 16) (hxG 16 a hin h))

def u16_7 (c : Nat) : Nat := match c with
  | 1 => 12
  | 3 => 8
  | 5 => 4
  | 8 => 14
  | 10 => 10
  | 12 => 6
  | 14 => 2
  | _ => 0
def v16_7 (c : Nat) : Nat := match c with
  | 0 => 2
  | 2 => 6
  | 4 => 10
  | 6 => 14
  | 9 => 4
  | 11 => 8
  | 13 => 12
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert16_7 : certG 16 [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0] u16_7 v16_7 = true := rfl

/-- X_16^n, row t = 7: 12#2 + 8#4 + 4#6 + 14#9 + 10#11 + 6#13 + 2#15 = 2#1 + 6#3 + 10#5 + 14#7 + 4#10 + 8#12 + 12#14. -/
theorem rel16_7 (a : List Nat) (hin : AllIn 15 a) (h : HodgeList 16 a) :
    dot 15 u16_7 (fun c => cnt (c + 1) a) = dot 15 v16_7 (fun c => cnt (c + 1) a) :=
  extract_lin 15 _ _ u16_7 v16_7 _ (fun c hc => beq_eq (all_range _ 15 cert16_7 c hc))
    (combine1 15 (qf 16) (rf 16) _ _ _ (units 16) (hxG 16 a hin h))

def u16_9 (c : Nat) : Nat := match c with
  | 0 => 2
  | 2 => 6
  | 4 => 10
  | 6 => 14
  | 9 => 4
  | 11 => 8
  | 13 => 12
  | _ => 0
def v16_9 (c : Nat) : Nat := match c with
  | 1 => 12
  | 3 => 8
  | 5 => 4
  | 8 => 14
  | 10 => 10
  | 12 => 6
  | 14 => 2
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert16_9 : certG 16 [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] u16_9 v16_9 = true := rfl

/-- X_16^n, row t = 9: 2#1 + 6#3 + 10#5 + 14#7 + 4#10 + 8#12 + 12#14 = 12#2 + 8#4 + 4#6 + 14#9 + 10#11 + 6#13 + 2#15. -/
theorem rel16_9 (a : List Nat) (hin : AllIn 15 a) (h : HodgeList 16 a) :
    dot 15 u16_9 (fun c => cnt (c + 1) a) = dot 15 v16_9 (fun c => cnt (c + 1) a) :=
  extract_lin 15 _ _ u16_9 v16_9 _ (fun c hc => beq_eq (all_range _ 15 cert16_9 c hc))
    (combine1 15 (qf 16) (rf 16) _ _ _ (units 16) (hxG 16 a hin h))

def u16_11 (c : Nat) : Nat := match c with
  | 0 => 6
  | 3 => 8
  | 6 => 10
  | 9 => 12
  | 10 => 2
  | 12 => 14
  | 13 => 4
  | _ => 0
def v16_11 (c : Nat) : Nat := match c with
  | 1 => 4
  | 2 => 14
  | 4 => 2
  | 5 => 12
  | 8 => 10
  | 11 => 8
  | 14 => 6
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert16_11 : certG 16 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] u16_11 v16_11 = true := rfl

/-- X_16^n, row t = 11: 6#1 + 8#4 + 10#7 + 12#10 + 2#11 + 14#13 + 4#14 = 4#2 + 14#3 + 2#5 + 12#6 + 10#9 + 8#12 + 6#15. -/
theorem rel16_11 (a : List Nat) (hin : AllIn 15 a) (h : HodgeList 16 a) :
    dot 15 u16_11 (fun c => cnt (c + 1) a) = dot 15 v16_11 (fun c => cnt (c + 1) a) :=
  extract_lin 15 _ _ u16_11 v16_11 _ (fun c hc => beq_eq (all_range _ 15 cert16_11 c hc))
    (combine1 15 (qf 16) (rf 16) _ _ _ (units 16) (hxG 16 a hin h))

def u16_13 (c : Nat) : Nat := match c with
  | 0 => 10
  | 1 => 4
  | 5 => 12
  | 6 => 6
  | 10 => 14
  | 11 => 8
  | 12 => 2
  | _ => 0
def v16_13 (c : Nat) : Nat := match c with
  | 2 => 2
  | 3 => 8
  | 4 => 14
  | 8 => 6
  | 9 => 12
  | 13 => 4
  | 14 => 10
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert16_13 : certG 16 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0] u16_13 v16_13 = true := rfl

/-- X_16^n, row t = 13: 10#1 + 4#2 + 12#6 + 6#7 + 14#11 + 8#12 + 2#13 = 2#3 + 8#4 + 14#5 + 6#9 + 12#10 + 4#14 + 10#15. -/
theorem rel16_13 (a : List Nat) (hin : AllIn 15 a) (h : HodgeList 16 a) :
    dot 15 u16_13 (fun c => cnt (c + 1) a) = dot 15 v16_13 (fun c => cnt (c + 1) a) :=
  extract_lin 15 _ _ u16_13 v16_13 _ (fun c hc => beq_eq (all_range _ 15 cert16_13 c hc))
    (combine1 15 (qf 16) (rf 16) _ _ _ (units 16) (hxG 16 a hin h))

def u16_15 (c : Nat) : Nat := match c with
  | 0 => 14
  | 1 => 12
  | 2 => 10
  | 3 => 8
  | 4 => 6
  | 5 => 4
  | 6 => 2
  | _ => 0
def v16_15 (c : Nat) : Nat := match c with
  | 8 => 2
  | 9 => 4
  | 10 => 6
  | 11 => 8
  | 12 => 10
  | 13 => 12
  | 14 => 14
  | _ => 0

set_option maxHeartbeats 0 in
theorem cert16_15 : certG 16 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] u16_15 v16_15 = true := rfl

/-- X_16^n, row t = 15: 14#1 + 12#2 + 10#3 + 8#4 + 6#5 + 4#6 + 2#7 = 2#9 + 4#10 + 6#11 + 8#12 + 10#13 + 12#14 + 14#15. -/
theorem rel16_15 (a : List Nat) (hin : AllIn 15 a) (h : HodgeList 16 a) :
    dot 15 u16_15 (fun c => cnt (c + 1) a) = dot 15 v16_15 (fun c => cnt (c + 1) a) :=
  extract_lin 15 _ _ u16_15 v16_15 _ (fun c hc => beq_eq (all_range _ 15 cert16_15 c hc))
    (combine1 15 (qf 16) (rf 16) _ _ _ (units 16) (hxG 16 a hin h))

end FermatRel

#print axioms FermatRel.hxG

#print axioms FermatRel.cert9_1

#print axioms FermatRel.rel9_1

#print axioms FermatRel.cert9_2

#print axioms FermatRel.rel9_2

#print axioms FermatRel.cert9_4

#print axioms FermatRel.rel9_4

#print axioms FermatRel.cert9_5

#print axioms FermatRel.rel9_5

#print axioms FermatRel.cert9_7

#print axioms FermatRel.rel9_7

#print axioms FermatRel.cert9_8

#print axioms FermatRel.rel9_8

#print axioms FermatRel.cert10_1

#print axioms FermatRel.rel10_1

#print axioms FermatRel.cert10_3

#print axioms FermatRel.rel10_3

#print axioms FermatRel.cert10_7

#print axioms FermatRel.rel10_7

#print axioms FermatRel.cert10_9

#print axioms FermatRel.rel10_9

#print axioms FermatRel.cert12_1

#print axioms FermatRel.rel12_1

#print axioms FermatRel.cert12_5

#print axioms FermatRel.rel12_5

#print axioms FermatRel.cert12_7

#print axioms FermatRel.rel12_7

#print axioms FermatRel.cert12_11

#print axioms FermatRel.rel12_11

#print axioms FermatRel.cert14_1

#print axioms FermatRel.rel14_1

#print axioms FermatRel.cert14_3

#print axioms FermatRel.rel14_3

#print axioms FermatRel.cert14_5

#print axioms FermatRel.rel14_5

#print axioms FermatRel.cert14_9

#print axioms FermatRel.rel14_9

#print axioms FermatRel.cert14_11

#print axioms FermatRel.rel14_11

#print axioms FermatRel.cert14_13

#print axioms FermatRel.rel14_13

#print axioms FermatRel.cert15_1

#print axioms FermatRel.rel15_1

#print axioms FermatRel.cert15_2

#print axioms FermatRel.rel15_2

#print axioms FermatRel.cert15_4

#print axioms FermatRel.rel15_4

#print axioms FermatRel.cert15_7

#print axioms FermatRel.rel15_7

#print axioms FermatRel.cert15_8

#print axioms FermatRel.rel15_8

#print axioms FermatRel.cert15_11

#print axioms FermatRel.rel15_11

#print axioms FermatRel.cert15_13

#print axioms FermatRel.rel15_13

#print axioms FermatRel.cert15_14

#print axioms FermatRel.rel15_14

#print axioms FermatRel.cert16_1

#print axioms FermatRel.rel16_1

#print axioms FermatRel.cert16_3

#print axioms FermatRel.rel16_3

#print axioms FermatRel.cert16_5

#print axioms FermatRel.rel16_5

#print axioms FermatRel.cert16_7

#print axioms FermatRel.rel16_7

#print axioms FermatRel.cert16_9

#print axioms FermatRel.rel16_9

#print axioms FermatRel.cert16_11

#print axioms FermatRel.rel16_11

#print axioms FermatRel.cert16_13

#print axioms FermatRel.rel16_13

#print axioms FermatRel.cert16_15

#print axioms FermatRel.rel16_15
