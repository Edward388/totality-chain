/-
  lib/ClassInv.lean — T46 shared library (G2314, for agent1 T49/T50): the inverse class, uniformly in P, Q.
  With F₀ = x² + xy + PQy², F₁ = Px² + xy + Qy², F₁′(x, y) = F₁(x, −y) = Px² − xy + Qy²:
    inv_gen      F₁(a,b)·F₁′(c,d) = F₀(−Pac − bc + Qbd, ad + bc)          ([F₁][F₁′] = 1 for every P, Q)
    rep_conj     F₁′ represents n ↔ F₁ represents n
    invRep       Rep F₁ m → Rep F₁′ n → Rep F₀ (m·n)
  (lib/ClassMul.inv_23/31/59 are the three instances.)
  Lean 4 core only, proofs by lib_int, no axioms.
-/
import lib.ClassMul

namespace LibClassInv
open LibInt LibDisjPQ LibClassMul

def F1' (P Q : Int) (x y : Int) : Int := F1 P Q x (-y)

theorem inv_gen (P Q a b c d : Int) :
    F1 P Q a b * F1' P Q c d = F0 P Q (-(P * (a * c)) - b * c + Q * (b * d)) (a * d + b * c) := by
  unfold F1' F1 F0; lib_int

theorem rep_conj (P Q n : Int) : Rep (F1' P Q) n ↔ Rep (F1 P Q) n :=
  ⟨fun ⟨x, y, h⟩ => ⟨x, -y, h⟩,
   fun ⟨x, y, h⟩ => ⟨x, -y, by unfold F1'; rw [← h]; unfold F1; lib_int⟩⟩

theorem invRep (P Q : Int) {m n : Int} : Rep (F1 P Q) m → Rep (F1' P Q) n → Rep (F0 P Q) (m * n) :=
  fun ⟨a, b, ha⟩ ⟨c, d, hc⟩ => ⟨_, _, by rw [← ha, ← hc]; exact (inv_gen P Q a b c d).symm⟩

end LibClassInv

#print axioms LibClassInv.inv_gen
#print axioms LibClassInv.rep_conj
#print axioms LibClassInv.invRep
