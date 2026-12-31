/-
  lib/IntLeLC.lean — T46 shared library, cycle 156: integer inequalities by linear combinations of hypotheses `lib_int_le_lc [h…] [c…]` (instead of omega).

  With hypotheses hᵢ : xᵢ ≤ yᵢ and natural coefficients cᵢ, if b − a = Σ cᵢ (yᵢ − xᵢ) is an integer ring identity (lib_int), then a ≤ b.
    step        S ≤ T, x ≤ y ⇒ S + c x ≤ T + c y
    fin         S ≤ T, b − a = T − S ⇒ a ≤ b
  Tests: x ≤ y, y ≤ z ⇒ x ≤ z;  a ≤ b ⇒ 3a − 1 ≤ 3b − 1;  x ≤ y, u ≤ v ⇒ x + 2u ≤ y + 2v.
  Lean 4 core only, no axioms.
-/
import lib.IntLe

namespace LibIntLeLC
open LibInt LibIntLe Lean Meta Elab Tactic

theorem step {S T x y : Int} (c : Nat) (hST : S ≤ T) (h : x ≤ y) : S + Int.ofNat c * x ≤ T + Int.ofNat c * y :=
  add_le_add' hST (mul_le_mul_left' (le_mk c (by lib_int)) h)

theorem fin {S T a b : Int} (hST : S ≤ T) (e : b - a = T - S) : a ≤ b := by
  obtain ⟨n, hn⟩ := le_ex hST
  exact le_mk n (e.trans hn)

theorem start : (0 : Int) ≤ 0 := le_refl' 0

elab "lib_int_le_lc" " [" hs:term,* "]" " [" cs:term,* "]" : tactic => withMainContext do
  let hs := hs.getElems
  let cs := cs.getElems
  if hs.size != cs.size then throwError "lib_int_le_lc: number of hypotheses and coefficients differ"
  let mut acc ← `(LibIntLeLC.start)
  for i in [0:hs.size] do
    acc ← `(LibIntLeLC.step $(cs[i]!) $acc $(hs[i]!))
  evalTactic (← `(tactic| exact LibIntLeLC.fin $acc (by lib_int)))

theorem t1 (x y z : Int) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by lib_int_le_lc [h1, h2] [1, 1]
theorem t2 (a b : Int) (h : a ≤ b) : 3 * a - 1 ≤ 3 * b - 1 := by lib_int_le_lc [h] [3]
theorem t3 (x y u v : Int) (h1 : x ≤ y) (h2 : u ≤ v) : x + 2 * u ≤ y + 2 * v := by lib_int_le_lc [h1, h2] [1, 2]

end LibIntLeLC

#print axioms LibIntLeLC.t1
#print axioms LibIntLeLC.t2
#print axioms LibIntLeLC.t3

#print axioms LibIntLeLC.step
#print axioms LibIntLeLC.fin
#print axioms LibIntLeLC.start
