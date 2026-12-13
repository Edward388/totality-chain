/-
  bsd/EvalBi.lean — BSD goal T39F-E1c-4 (scaling of evalK values): for canonical elements of K = ℚ[t]/(g) and a
  bihomogeneous integer polynomial p of degree (d₁, d₂) in the first a variables and the rest,
    evalK p (t·x, u·y) = t^d₁ u^d₂ · evalK p (x, y),
  read on the lists (bsd/HomScale2.eval_bi in the ring kRing, carried to evalK by bsd/KEval.eval_val).
    map_val2, map_val    the scaled vectors, read on the lists
    evalK_bi             the statement
  Lean 4 core plus bsd/KEval, bsd/HomScale2. Proofs by hand.
-/
import bsd.KEval
import bsd.HomScale2

namespace EvalBi
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval HomScale2

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

theorem map_val2 (u : Kt g) : ∀ X : List (Kt g),
    (X.map ((kRing g n hg hg1).mul u)).map Subtype.val = X.map (fun x => kmul g u.1 x.1)
  | [] => rfl
  | x :: X => congrArg (List.cons (kmul g u.1 x.1)) (map_val2 u X)

theorem map_val (t u : Kt g) : ∀ X1 X2 : List (Kt g),
    (X1.map ((kRing g n hg hg1).mul t) ++ X2.map ((kRing g n hg hg1).mul u)).map Subtype.val
      = X1.map (fun x => kmul g t.1 x.1) ++ X2.map (fun x => kmul g u.1 x.1)
  | [], X2 => map_val2 g n hg hg1 u X2
  | x :: X1, X2 => congrArg (List.cons (kmul g t.1 x.1)) (map_val t u X1 X2)

include hg hg1 in
/-- **evalK of a bihomogeneous polynomial at scaled canonical vectors.** -/
theorem evalK_bi (t u : Kt g) (a d1 d2 : Nat) (X1 X2 : List (Kt g)) (p : IPoly) (h1 : X1.length = a)
    (hH : BiHomog a p d1 d2) (hl : ∀ m, m ∈ p → m.2.length ≤ a + X2.length) :
    evalK g p (X1.map (fun x => kmul g t.1 x.1) ++ X2.map (fun x => kmul g u.1 x.1))
      = kmul g (kmul g (powG (kmul g) (kone g) t.1 d1) (powG (kmul g) (kone g) u.1 d2))
          (evalK g p ((X1 ++ X2).map Subtype.val)) := by
  have E := congrArg Subtype.val
    (eval_bi (kRing g n hg hg1) (kofIntK g n hg hg1) t u a d1 d2 X1 X2 p h1 hH hl)
  rw [eval_val g n hg hg1, map_val g n hg hg1 t u X1 X2] at E
  rw [E]
  show kmul g (kmul g (powG (kRing g n hg hg1).mul (kRing g n hg hg1).one t d1).1
      (powG (kRing g n hg hg1).mul (kRing g n hg hg1).one u d2).1)
      (evalG (kRing g n hg hg1).add (kRing g n hg hg1).mul (kRing g n hg hg1).zero (kRing g n hg hg1).one
        (kofIntK g n hg hg1) p (X1 ++ X2)).1 = _
  rw [pow_val g n hg hg1, pow_val g n hg hg1, eval_val g n hg hg1]

end

end EvalBi

#print axioms EvalBi.map_val2
#print axioms EvalBi.map_val
#print axioms EvalBi.evalK_bi
