/-
  T330 piece 3022. found/Pnp3022 -- H67 route (i), MagU piece MU0a: binary numbers as bit lists and their comparison.
  For a near-linear uniform decider, numbers of size N must be stored in binary (lg N bits), not in unary. A bit list
  is read most significant bit first: valB (b :: l) = b * 2^|l| + valB l, and valB l < 2^|l| (valB_lt). leL compares two
  bit lists of the same length by one right fold (the first differing bit decides, stepL), so it is a single listrec
  over the paired bits. leL a b = true gives valB a <= valB b, and leL a b = false gives valB b < valB a (leL_sound).
    * bv, valB, valB_lt, stepL, leL, leL_sound.
  CIC dependence: none.
-/
import found.Pnp2995
namespace Found.Pnp3022
set_option autoImplicit false
open Found.Pnp2995 (pow_succ2)

/-- the value of one bit at weight w. -/
def bv : Bool -> Nat -> Nat
  | true, w => w
  | false, _ => 0

theorem bv_le : forall (b : Bool) (w : Nat), bv b w <= w
  | true, _ => Nat.le_refl _
  | false, _ => Nat.zero_le _

/-- the value of a bit list, most significant bit first. -/
def valB : List Bool -> Nat
  | [] => 0
  | b :: l => bv b (2 ^ l.length) + valB l

theorem valB_lt : forall l : List Bool, valB l < 2 ^ l.length
  | [] => Nat.le_refl 1
  | b :: l => by
    show bv b (2 ^ l.length) + valB l < 2 ^ (l.length + 1)
    rw [pow_succ2]
    exact Nat.add_lt_add_of_le_of_lt (bv_le b _) (valB_lt l)

/-- one step of the comparison, most significant bit first: the first differing bit decides. -/
def stepL : Bool -> Bool -> Bool -> Bool
  | false, false, c => c
  | true, true, c => c
  | false, true, _ => true
  | true, false, _ => false

/-- comparison of two bit lists of the same length. -/
def leL : List Bool -> List Bool -> Bool
  | [], [] => true
  | [], _ :: _ => true
  | _ :: _, [] => true
  | x :: a, y :: b => stepL x y (leL a b)

/-- **the comparison is correct.** -/
theorem leL_sound : forall a b : List Bool, a.length = b.length ->
    (leL a b = true -> valB a <= valB b) /\ (leL a b = false -> valB b < valB a)
  | [], [], _ => ⟨fun _ => Nat.le_refl 0, fun h => (nomatch h)⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
    have hl : a.length = b.length := Nat.succ.inj h
    have ih := leL_sound a b hl
    cases x with
    | false =>
      cases y with
      | false =>
        exact ⟨fun h1 => Nat.add_le_add_left (ih.1 h1) 0, fun h1 => Nat.add_lt_add_left (ih.2 h1) 0⟩
      | true =>
        refine ⟨fun _ => ?_, fun h1 => (nomatch h1)⟩
        show 0 + valB a <= 2 ^ b.length + valB b
        rw [Nat.zero_add, ← hl]
        exact Nat.le_trans (Nat.le_of_lt (valB_lt a)) (Nat.le_add_right _ _)
    | true =>
      cases y with
      | false =>
        refine ⟨fun h1 => (nomatch h1), fun _ => ?_⟩
        show 0 + valB b < 2 ^ a.length + valB a
        rw [Nat.zero_add, hl]
        exact Nat.lt_of_lt_of_le (valB_lt b) (Nat.le_add_right _ _)
      | true =>
        refine ⟨fun h1 => ?_, fun h1 => ?_⟩
        · show 2 ^ a.length + valB a <= 2 ^ b.length + valB b
          rw [hl]
          exact Nat.add_le_add_left (ih.1 h1) _
        · show 2 ^ b.length + valB b < 2 ^ a.length + valB a
          rw [hl]
          exact Nat.add_lt_add_left (ih.2 h1) _

end Found.Pnp3022

#print axioms Found.Pnp3022.bv_le
#print axioms Found.Pnp3022.valB_lt
#print axioms Found.Pnp3022.leL_sound
