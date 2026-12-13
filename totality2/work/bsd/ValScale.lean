/-
  bsd/ValScale.lean — BSD goal T39F-E1c-4 (a tuple at scaled representatives): if every polynomial of the tuple is
  bihomogeneous of the same degree (d₁, d₂), its values (stmt/bsdf/Sha.valAt) at (t·x, u·y) are its values at
  (x, y) times s = t^d₁ u^d₂ (bsd/EvalBi.evalK_bi entry by entry), in the right-multiplied form of bsd/PropScale.
    valAt_bi    the statement
  Lean 4 core plus bsd/EvalBi. Proofs by hand.
-/
import bsd.EvalBi

namespace ValScale
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval EvalBi

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- **Values of a tuple of one bidegree at scaled representatives.** -/
theorem valAt_bi (t u : Kt g) (a d1 d2 : Nat) (X1 X2 : List (Kt g)) (h1 : X1.length = a) :
    ∀ tup : List IPoly, (∀ p, p ∈ tup → BiHomog a p d1 d2) →
      (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ a + X2.length) →
      valAt g tup (X1.map (fun x => kmul g t.1 x.1) ++ X2.map (fun x => kmul g u.1 x.1))
        = (valAt g tup ((X1 ++ X2).map Subtype.val)).map
            (fun y => kmul g y (kmul g (powG (kmul g) (kone g) t.1 d1) (powG (kmul g) (kone g) u.1 d2)))
  | [], _, _ => rfl
  | p :: tup, hH, hl => by
    show evalK g p (X1.map (fun x => kmul g t.1 x.1) ++ X2.map (fun x => kmul g u.1 x.1))
        :: valAt g tup (X1.map (fun x => kmul g t.1 x.1) ++ X2.map (fun x => kmul g u.1 x.1))
      = kmul g (evalK g p ((X1 ++ X2).map Subtype.val))
          (kmul g (powG (kmul g) (kone g) t.1 d1) (powG (kmul g) (kone g) u.1 d2))
        :: (valAt g tup ((X1 ++ X2).map Subtype.val)).map
            (fun y => kmul g y (kmul g (powG (kmul g) (kone g) t.1 d1) (powG (kmul g) (kone g) u.1 d2)))
    rw [evalK_bi g n hg hg1 t u a d1 d2 X1 X2 p h1 (hH p (List.Mem.head _)) (hl p (List.Mem.head _)),
      kmul_comm g n hg hg1 (kmul g (powG (kmul g) (kone g) t.1 d1) (powG (kmul g) (kone g) u.1 d2))
        (evalK g p ((X1 ++ X2).map Subtype.val)),
      valAt_bi t u a d1 d2 X1 X2 h1 tup (fun q hq => hH q (List.Mem.tail p hq)) (fun q hq => hl q (List.Mem.tail p hq))]

end

end ValScale

#print axioms ValScale.valAt_bi
