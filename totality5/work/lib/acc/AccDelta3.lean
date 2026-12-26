/-
  lib/acc/AccDelta3.lean — T46 shared library, P vs NP cell 5' (round 537). Iterated mod-2 differences of a
  period-3 Boolean function phi(w mod 3): the top-degree coefficient of a 0/1-weight MOD_3 gate on a set of size d
  is (Delta^d phi)(0). For non-constant phi and d >= 1, two consecutive coefficients are never both zero
  (no_two_zero); the sequence has period 3 from d = 1 on (it_period).
    T3, dl, it, it_succ, dl4, it_period, nc_one, no_two_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDelta3
set_option autoImplicit false

/-- A period-3 Boolean function, by its values at 0, 1, 2. -/
structure T3 where
  a : Bool
  b : Bool
  c : Bool

/-- Mod-2 difference: (Delta g)(w) = g(w) xor g(w+1). -/
def dl (t : T3) : T3 := ⟨xor t.a t.b, xor t.b t.c, xor t.c t.a⟩

def it : Nat → T3 → T3
  | 0, t => t
  | d + 1, t => it d (dl t)

theorem it_succ : ∀ d t, it (d + 1) t = dl (it d t)
  | 0, _ => rfl
  | d + 1, t => it_succ d (dl t)

theorem dl4 (t : T3) : dl (dl (dl (dl t))) = dl t := by
  cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem it_period (t : T3) : ∀ d, it (d + 1 + 3) t = it (d + 1) t
  | 0 => dl4 t
  | d + 1 => by
    rw [it_succ (d + 1 + 3), it_period t d, ← it_succ]

def nc (t : T3) : Bool := !(Nat.beq (cond t.a 1 0 + cond t.b 1 0 + cond t.c 1 0) 0) && !(Nat.beq (cond t.a 1 0 + cond t.b 1 0 + cond t.c 1 0) 3)

theorem nc_one (t : T3) (h : nc t = true) : (dl t).a = true ∨ (dl (dl t)).a = true := by
  revert h
  cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

theorem nc_dl (t : T3) (h : nc t = true) : nc (dl t) = true := by
  revert h
  cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

theorem nc_it (t : T3) (h : nc t = true) : ∀ d, nc (it d t) = true
  | 0 => h
  | d + 1 => by rw [it_succ]; exact nc_dl _ (nc_it t h d)

theorem nc_zero_a (t : T3) (h : nc t = true) (h0 : (dl t).a = false) : (dl (dl t)).a = true := by
  revert h h0
  cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

/-- **For non-constant phi, consecutive top coefficients are never both zero (d >= 1).** -/
theorem no_two_zero (t : T3) (h : nc t = true) (d : Nat) :
    (it (d + 1) t).a = true ∨ (it (d + 2) t).a = true := by
  cases e : (it (d + 1) t).a
  · right
    show (it (d + 1 + 1) t).a = true
    rw [it_succ (d + 1), it_succ d]
    rw [it_succ d] at e
    exact nc_zero_a _ (nc_it t h d) e
  · exact Or.inl rfl

end LibAccDelta3

#print axioms LibAccDelta3.it_succ
#print axioms LibAccDelta3.dl4
#print axioms LibAccDelta3.it_period
#print axioms LibAccDelta3.nc_one
#print axioms LibAccDelta3.nc_dl
#print axioms LibAccDelta3.nc_it
#print axioms LibAccDelta3.nc_zero_a
#print axioms LibAccDelta3.no_two_zero
