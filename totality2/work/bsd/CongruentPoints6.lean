/-
  bsd/CongruentPoints6.lean — T39 cycle 233 (goal G5, part 1): points for two more rank-1 n in 801–1000.

  Lean 4 core, rfl. a2_cfill6 (2-descent quartics, bound 5000) found points for n = 807, 815 (ĥ = 33.7, 36.2:
  beyond any naive search), #Ш_an = 1 for both (NUMERIC_BSD_CONGRUENT_FILL6.jsonl). Rows (n, x > 0?, a, b, c) with
  x = ±a/b², y = c/b³, checked on y² = x³ − n²x as in CongruentPoints5. 29 rank-1 n in 801–1000 remain without a point.
-/
import bsd.CongruentPoints5

namespace CongruentPoints6
open CongruentPoints5

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
  (807, true, 122761831260084025, 11180341, 24512895246628929278529820),
  (815, true, 38250380530932025, 1497249, 7472357701524664067188900)]

theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl

end CongruentPoints6

#print axioms CongruentPoints6.on_curve
