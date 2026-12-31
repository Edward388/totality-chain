/-
  lib/ClassMul.lean — T46 shared library (G2312, for agent1 T49/T50): the multiplication table of represented sets
  for the order-three class groups of discriminants −23, −31, −59 (F₀ = x² + xy + PQy², F₁ = Px² + xy + Qy²,
  (P, Q) = (2, 3), (2, 4), (3, 5); F₁′(x, y) = F₁(x, −y) represents the same numbers):
    mul00       F₀·F₀ ⊆ F₀            (norm multiplicativity, any P, Q)
    mul01       F₀·F₁ ⊆ F₁            (lib/DisjPQ.compA, any P, Q)
    mul11_23, mul11_31, mul11_59      F₁·F₁ ⊆ F₁   (lib/Comp23.sq1, lib/Comp3159.sq31, sq59, then y ↦ −y)
    mul111_23, mul111_31, mul111_59   F₁·F₁·F₁ ⊆ F₀  ([F₁]³ = 1)
  Represented sets: Rep F n := ∃ x y, F x y = n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DisjPQ
import lib.Comp3159

namespace LibClassMul
open LibInt LibDisjPQ

def Rep (F : Int → Int → Int) (n : Int) : Prop := ∃ x y : Int, F x y = n

theorem mul00 (P Q : Int) {m n : Int} : Rep (F0 P Q) m → Rep (F0 P Q) n → Rep (F0 P Q) (m * n) :=
  fun ⟨a, b, ha⟩ ⟨c, d, hc⟩ => ⟨a * c - P * Q * (b * d), a * d + b * c + b * d, by
    rw [← ha, ← hc]; unfold F0; lib_int⟩

theorem mul01 (P Q : Int) {m n : Int} : Rep (F0 P Q) m → Rep (F1 P Q) n → Rep (F1 P Q) (m * n) :=
  fun ⟨a, b, ha⟩ ⟨c, d, hc⟩ => ⟨_, _, by rw [← ha, ← hc]; exact (compA P Q a b c d).symm⟩

theorem mul11_23 {m n : Int} : Rep (F1 2 3) m → Rep (F1 2 3) n → Rep (F1 2 3) (m * n) :=
  fun ⟨a, b, ha⟩ ⟨c, d, hc⟩ => ⟨-(a * c) + a * d + b * c + 2 * (b * d), -(-(a * c) - a * d - b * c + b * d), by
    rw [← ha, ← hc]; unfold F1; lib_int⟩

theorem mul11_31 {m n : Int} : Rep (F1 2 4) m → Rep (F1 2 4) n → Rep (F1 2 4) (m * n) :=
  fun ⟨a, b, ha⟩ ⟨c, d, hc⟩ => ⟨-(2 * (a * d)) - 2 * (b * c) - b * d, -(a * c - 2 * (b * d)), by
    rw [← ha, ← hc]; unfold F1; lib_int⟩

theorem mul11_59 {m n : Int} : Rep (F1 3 5) m → Rep (F1 3 5) n → Rep (F1 3 5) (m * n) :=
  fun ⟨a, b, ha⟩ ⟨c, d, hc⟩ => ⟨-(a * c) - 2 * (a * d) - 2 * (b * c) + b * d, -(a * c - a * d - b * c - 2 * (b * d)), by
    rw [← ha, ← hc]; unfold F1; lib_int⟩

/-- F₁(x, y)·F₁(z, w) as F₁′, then times F₁ lands in F₀ (the inverse class). -/
theorem inv_23 {m n : Int} : Rep (F1 2 3) m → Rep (fun x y => F1 2 3 x (-y)) n → Rep (F0 2 3) (m * n) :=
  fun ⟨a, b, ha⟩ ⟨c, d, hc⟩ => ⟨-(2 * (a * c)) - b * c + 3 * (b * d), a * d + b * c, by
    rw [← ha, ← hc]; dsimp only; unfold F0 F1; lib_int⟩

theorem inv_31 {m n : Int} : Rep (F1 2 4) m → Rep (fun x y => F1 2 4 x (-y)) n → Rep (F0 2 4) (m * n) :=
  fun ⟨a, b, ha⟩ ⟨c, d, hc⟩ => ⟨-(2 * (a * c)) - b * c + 4 * (b * d), a * d + b * c, by
    rw [← ha, ← hc]; dsimp only; unfold F0 F1; lib_int⟩

theorem inv_59 {m n : Int} : Rep (F1 3 5) m → Rep (fun x y => F1 3 5 x (-y)) n → Rep (F0 3 5) (m * n) :=
  fun ⟨a, b, ha⟩ ⟨c, d, hc⟩ => ⟨-(3 * (a * c)) - b * c + 5 * (b * d), a * d + b * c, by
    rw [← ha, ← hc]; dsimp only; unfold F0 F1; lib_int⟩

/-- **[F₁]³ = 1** for −23: a product of three F₁-values is an F₀-value. -/
theorem mul111_23 {l m n : Int} (hl : Rep (F1 2 3) l) (hm : Rep (F1 2 3) m) (hn : Rep (F1 2 3) n) :
    Rep (F0 2 3) (n * (l * m)) := by
  obtain ⟨a, b, ha⟩ := hl
  obtain ⟨c, d, hc⟩ := hm
  exact inv_23 hn ⟨-(a * c) + a * d + b * c + 2 * (b * d), -(a * c) - a * d - b * c + b * d, by
    rw [← ha, ← hc]; dsimp only; unfold F1; lib_int⟩

theorem mul111_31 {l m n : Int} (hl : Rep (F1 2 4) l) (hm : Rep (F1 2 4) m) (hn : Rep (F1 2 4) n) :
    Rep (F0 2 4) (n * (l * m)) := by
  obtain ⟨a, b, ha⟩ := hl
  obtain ⟨c, d, hc⟩ := hm
  exact inv_31 hn ⟨-(2 * (a * d)) - 2 * (b * c) - b * d, a * c - 2 * (b * d), by
    rw [← ha, ← hc]; dsimp only; unfold F1; lib_int⟩

theorem mul111_59 {l m n : Int} (hl : Rep (F1 3 5) l) (hm : Rep (F1 3 5) m) (hn : Rep (F1 3 5) n) :
    Rep (F0 3 5) (n * (l * m)) := by
  obtain ⟨a, b, ha⟩ := hl
  obtain ⟨c, d, hc⟩ := hm
  exact inv_59 hn ⟨-(a * c) - 2 * (a * d) - 2 * (b * c) + b * d, a * c - a * d - b * c - 2 * (b * d), by
    rw [← ha, ← hc]; dsimp only; unfold F1; lib_int⟩

end LibClassMul

#print axioms LibClassMul.mul00
#print axioms LibClassMul.mul01
#print axioms LibClassMul.mul11_23
#print axioms LibClassMul.mul11_31
#print axioms LibClassMul.mul11_59
#print axioms LibClassMul.mul111_23
#print axioms LibClassMul.mul111_31
#print axioms LibClassMul.mul111_59

#print axioms LibClassMul.inv_23
#print axioms LibClassMul.inv_31
#print axioms LibClassMul.inv_59
