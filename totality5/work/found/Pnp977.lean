/-
  T330 piece 977. found/Pnp977 -- bounded existence as a Boolean (route (a)-3, toward KanS in
  SigK 3: the levels of SigK are Boolean languages, so "there is y of length at most N with f y"
  is written as a finite search over all strings of length at most N; the levels V1, V2 of
  Kannan's language are such searches).

  anyL f l: some member of l satisfies f. upTo N lists every string of length at most N.
  exB N f = anyL f (upTo N), and exB N f = true iff some y with |y| <= N has f y = true (exB_iff).
    * anyL, upTo, exB; anyL_iff, upTo_mem, upTo_len, exB_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp8

namespace Found.Pnp977

open Found.Pnp8 (allBits InL InL_app_l InL_app_r InL_app_inv allBits_complete allBits_len)

def anyL (f : List Bool -> Bool) : List (List Bool) -> Bool
  | [] => false
  | y :: ys => f y || anyL f ys

def upTo : Nat -> List (List Bool)
  | 0 => allBits 0
  | n + 1 => upTo n ++ allBits (n + 1)

def exB (N : Nat) (f : List Bool -> Bool) : Bool := anyL f (upTo N)

theorem anyL_iff (f : List Bool -> Bool) : forall l : List (List Bool),
    anyL f l = true <-> Exists fun y => InL y l /\ f y = true
  | [] => ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => False.elim h⟩
  | y :: ys => by
    refine ⟨fun h => ?_, fun ⟨z, hz, hf⟩ => ?_⟩
    · cases e : f y with
      | true => exact ⟨y, Or.inl rfl, e⟩
      | false =>
        have h' : anyL f ys = true := by
          have : (f y || anyL f ys) = true := h
          rw [e] at this; exact this
        obtain ⟨z, hz, hf⟩ := (anyL_iff f ys).1 h'
        exact ⟨z, Or.inr hz, hf⟩
    · show (f y || anyL f ys) = true
      cases hz with
      | inl e => rw [← e, hf]; rfl
      | inr hz' =>
        rw [(anyL_iff f ys).2 ⟨z, hz', hf⟩]
        cases f y <;> rfl

theorem upTo_mem : forall (N : Nat) (y : List Bool), y.length <= N -> InL y (upTo N)
  | 0, y, h => by
    have e : y.length = 0 := Nat.le_antisymm h (Nat.zero_le _)
    have := allBits_complete y
    rw [e] at this; exact this
  | N + 1, y, h => by
    cases Nat.lt_or_ge y.length (N + 1) with
    | inl lt => exact InL_app_l y _ _ (upTo_mem N y (Nat.le_of_lt_succ lt))
    | inr ge =>
      have e : y.length = N + 1 := Nat.le_antisymm h ge
      have := allBits_complete y
      rw [e] at this
      exact InL_app_r y _ (upTo N) this

theorem upTo_len : forall (N : Nat) (y : List Bool), InL y (upTo N) -> y.length <= N
  | 0, y, h => Nat.le_of_eq (allBits_len 0 y h)
  | N + 1, y, h => by
    cases InL_app_inv y _ (upTo N) h with
    | inl h1 => exact Nat.le_succ_of_le (upTo_len N y h1)
    | inr h2 => exact Nat.le_of_eq (allBits_len (N + 1) y h2)

theorem exB_iff (N : Nat) (f : List Bool -> Bool) :
    exB N f = true <-> Exists fun y => y.length <= N /\ f y = true :=
  (anyL_iff f (upTo N)).trans ⟨fun ⟨y, hy, hf⟩ => ⟨y, upTo_len N y hy, hf⟩,
    fun ⟨y, hy, hf⟩ => ⟨y, upTo_mem N y hy, hf⟩⟩

end Found.Pnp977

#print axioms Found.Pnp977.anyL_iff
#print axioms Found.Pnp977.upTo_mem
#print axioms Found.Pnp977.upTo_len
#print axioms Found.Pnp977.exB_iff
