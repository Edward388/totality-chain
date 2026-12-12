/-
  lang/SCProjSp — SC_MAP step S8 (projective space), linear-algebra core.
  H^*(P^n) has basis e_k = L^k · 1 (k = 0 … n), one string with m = n (lang/SCLam). Let ε be the operator
  e_n ↦ e_0, e_k ↦ 0 (k < n): it is the action of the algebraic correspondence [pt × P^n] (class of a point
  pulled back, pushed forward), so it is algebraic, as is L (the hyperplane class). Then the compositions
      E_(a,b) = L^a ∘ ε ∘ L^s      (b + s = n)
  are the matrix units e_b ↦ e_a (units_at, units_below, units_above), and Λ from H^(2j+2) to H^(2j) is
  c(j + 1) E_(j, j+1) (lam_units). So Λ is a combination of algebraic operators: B(P^n) at the level of the
  string (the full statement adds the Künneth projectors, also algebraic on P^n).
    Lpow s v                L^s
    eps n v                 ε
    lpow_shift, lpow_low    (L^s v)(j + s) = v j,  (L^s v) j = 0 for j < s
  Lean 4 core plus lang/SCLam; proofs by hand, no axioms.
-/
import lang.SCLam

namespace SCProjSp

open SCLam

/-- L^s. -/
def Lpow : Nat → (Nat → Int) → Nat → Int
  | 0, v => v
  | s + 1, v => Lop (Lpow s v)

/-- ε: e_n ↦ e_0. -/
def eps (n : Nat) (v : Nat → Int) : Nat → Int
  | 0 => v n
  | _ + 1 => 0

theorem lpow_shift (v : Nat → Int) (j : Nat) : ∀ s, Lpow s v (j + s) = v j
  | 0 => rfl
  | s + 1 => lpow_shift v j s

theorem lpow_low (v : Nat → Int) : ∀ s j, j < s → Lpow s v j = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | s + 1, j + 1, h => lpow_low v s j (Nat.lt_of_succ_lt_succ h)

/-- (E_(a,b) v) at a is v b (b + s = n). -/
theorem units_at (v : Nat → Int) (a b s : Nat) : Lpow a (eps (b + s) (Lpow s v)) (0 + a) = v b :=
  (lpow_shift (eps (b + s) (Lpow s v)) 0 a).trans (lpow_shift v b s)

/-- (E_(a,b) v) is 0 below a. -/
theorem units_below (v : Nat → Int) (a b s j : Nat) (h : j < a) : Lpow a (eps (b + s) (Lpow s v)) j = 0 :=
  lpow_low _ a j h

/-- (E_(a,b) v) is 0 above a. -/
theorem units_above (v : Nat → Int) (a b s j : Nat) : Lpow a (eps (b + s) (Lpow s v)) (j + 1 + a) = 0 :=
  lpow_shift (eps (b + s) (Lpow s v)) (j + 1) a

theorem zero_add' : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (zero_add' a)

/-- **Λ from degree 2j + 2 to 2j is c(j + 1) E_(j, j+1)** on H^*(P^n), n = j + 1 + s. -/
theorem lam_units (v : Nat → Int) (j s : Nat) :
    Lam (Int.ofNat (j + 1 + s)) v j
      = cc (Int.ofNat (j + 1 + s)) (Int.ofNat (j + 1)) * Lpow j (eps (j + 1 + s) (Lpow s v)) j := by
  show cc (Int.ofNat (j + 1 + s)) (Int.ofNat (j + 1)) * v (j + 1) = _
  rw [← units_at v j (j + 1) s, zero_add' j]

end SCProjSp

#print axioms SCProjSp.Lpow
#print axioms SCProjSp.eps
#print axioms SCProjSp.lpow_shift
#print axioms SCProjSp.lpow_low
#print axioms SCProjSp.units_at
#print axioms SCProjSp.units_below
#print axioms SCProjSp.units_above
#print axioms SCProjSp.zero_add'
#print axioms SCProjSp.lam_units
