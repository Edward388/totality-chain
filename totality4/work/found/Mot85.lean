/-
  T333 piece Mot85. found/Mot85 -- the weak Nullstellensatz for two polynomials in one variable:
  over an algebraically closed field, if f and g have no common zero in P^1 (no common root, and
  not both top coefficients 0), then 1 = f A + g B in F[x].

  By Mot81 proj_iff the resultant c = Res(f, g) is /= 0; by Mot62 res_ideal, c = f A + g B in F[x];
  multiplying by the constant 1/c gives 1 = f (A/c) + g (B/c) (unit_comb). With the top coefficient
  of f nonzero, "no common root" suffices (null_one).
    * unit_comb, null_proj, null_one.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot84

namespace Found.Mot85

open DetChain (CRing right_distrib)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU res)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest PolT mk polRing)
open Found.Mot62 (cH res_ideal)
open Found.Mot70 (ne_of_beq)
open Found.Mot81 (proj_iff)

section
variable {R : Type} (F : Fld R) (Z : ZTest F.toCRing)

/-- A nonzero constant c = f A + g B gives 1 = f A' + g B'. -/
theorem unit_comb (c : R) (hc : c = F.zero -> False) (f g : List R) (A B : PolT F.toCRing Z)
    (e : (cH F.toCRing Z).f c = (polRing F.toCRing Z).add ((polRing F.toCRing Z).mul (mk F.toCRing Z f) A)
      ((polRing F.toCRing Z).mul (mk F.toCRing Z g) B)) :
    Exists fun A' : PolT F.toCRing Z => Exists fun B' : PolT F.toCRing Z =>
      (polRing F.toCRing Z).one = (polRing F.toCRing Z).add ((polRing F.toCRing Z).mul (mk F.toCRing Z f) A')
        ((polRing F.toCRing Z).mul (mk F.toCRing Z g) B') := by
  refine ⟨(polRing F.toCRing Z).mul A ((cH F.toCRing Z).f (F.inv c)),
    (polRing F.toCRing Z).mul B ((cH F.toCRing Z).f (F.inv c)), ?_⟩
  rw [<- (cH F.toCRing Z).one, <- F.mul_inv c hc, (cH F.toCRing Z).mul, e,
    right_distrib (polRing F.toCRing Z), (polRing F.toCRing Z).mul_assoc, (polRing F.toCRing Z).mul_assoc]

/-- No common zero in P^1: 1 lies in the ideal (f, g). -/
theorem null_proj (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1)
    (hno : forall a, evalU F.toCRing a f = F.zero -> evalU F.toCRing a g = F.zero -> False)
    (hinf : coef F.toCRing f (m + 1) = F.zero -> coef F.toCRing g n = F.zero -> False) :
    Exists fun A : PolT F.toCRing Z => Exists fun B : PolT F.toCRing Z =>
      (polRing F.toCRing Z).one = (polRing F.toCRing Z).add ((polRing F.toCRing Z).mul (mk F.toCRing Z f) A)
        ((polRing F.toCRing Z).mul (mk F.toCRing Z g) B) := by
  have hc : res F.toCRing f g n (n + (m + 1)) = F.zero -> False := fun h => by
    cases (proj_iff F closed f g n m hf hgl).mp h with
    | inl h1 =>
      have ⟨a, ha, hb⟩ := h1
      exact hno a ha hb
    | inr h2 => exact hinf h2.1 h2.2
  have ⟨A, B, e⟩ := res_ideal F.toCRing Z f g n m hf hgl
  exact unit_comb F Z _ hc f g A B e

/-- Top coefficient of f nonzero and no common root: 1 lies in the ideal (f, g). -/
theorem null_one (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1)
    (hlead : coef F.toCRing f (m + 1) = F.zero -> False)
    (hno : forall a, evalU F.toCRing a f = F.zero -> evalU F.toCRing a g = F.zero -> False) :
    Exists fun A : PolT F.toCRing Z => Exists fun B : PolT F.toCRing Z =>
      (polRing F.toCRing Z).one = (polRing F.toCRing Z).add ((polRing F.toCRing Z).mul (mk F.toCRing Z f) A)
        ((polRing F.toCRing Z).mul (mk F.toCRing Z g) B) :=
  null_proj F Z closed f g n m hf hgl hno (fun h _ => hlead h)

end

end Found.Mot85

#print axioms Found.Mot85.unit_comb
#print axioms Found.Mot85.null_proj
#print axioms Found.Mot85.null_one
