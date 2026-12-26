/-
  bsd/TrivAct.lean — BSD goal T39F-E1c-5a (the first action clause of the trivial torsor): the curve E itself, as
  TorsorData with equations [eqE E] in P^2 and action cov E = [L9, L6], satisfies the first clause of IsTorsor over
  every K = Q[t]/(g) with g monic of degree n + 1 and NF g: for every P in E(K) and every c in C(K) = E(K) there is
  w in C(K) with mu(P, c) = w. From bsd/MapsPt.maps_pt by splitting the length-three coordinate lists.
    trivT        the trivial torsor data
    len3         a list of length three is [a, b, c]
    act_one      the statement
  Lean 4 core plus bsd/MapsPt. Proofs by hand.
-/
import bsd.MapsPt

namespace TrivAct
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing

/-- The trivial torsor: E itself in P^2 with the action of the addition law. -/
def trivT (E : WCurve) : TorsorData := ⟨2, [eqE E], MapsAtO.cov E⟩

theorem len3 : ∀ (v : List QP), v.length = 2 + 1 → ∃ a b c, v = [a, b, c]
  | [a, b, c], _ => ⟨a, b, c, rfl⟩
  | [], h => Nat.noConfusion h
  | [_], h => Nat.noConfusion (Nat.succ.inj h)
  | [_, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
  | _ :: _ :: _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- **The action sends E(K) x C(K) into C(K) for the trivial torsor.** -/
theorem act_one (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) :
    ∀ P c, PtE g E P → PtX g (trivT E).n (trivT E).eqs c →
      ∃ w, PtX g (trivT E).n (trivT E).eqs w ∧ MapsTo g (trivT E).mu (P ++ c) w := by
  intro P c hP hc
  have ⟨X1, Y1, Z1, e1⟩ := len3 P hP.1.1
  have ⟨X2, Y2, Z2, e2⟩ := len3 c hc.1.1
  subst e1
  subst e2
  exact MapsPt.maps_pt g n hg hg1 hnf hone E hd X1 Y1 Z1 X2 Y2 Z2 hP hc

end

end TrivAct

#print axioms TrivAct.trivT
#print axioms TrivAct.len3
#print axioms TrivAct.act_one
