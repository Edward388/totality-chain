/-
  bsd/ValK.lean — BSD goal T39F-E1c-4 (values of a cover are canonical): if the entries of xs are canonical elements
  of K then so is evalK g p xs for every integer polynomial p (bsd/KEval.eval_val on the lifted list), hence every
  entry of valAt g tup xs (the hypothesis hval of bsd/MapsUniq).
    liftL, lift_val   lift a list of canonical elements to K
    evalK_K, valAt_K  the statement
  Lean 4 core plus bsd/KEval. Proofs by hand.
-/
import bsd.KEval

namespace ValK
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing KEval

/-- Lift a list of canonical elements to K. -/
def liftL (g : QP) : (xs : List QP) → (∀ a, a ∈ xs → KElt g a) → List (Kt g)
  | [], _ => []
  | x :: xs, h => ⟨x, h x (List.Mem.head _)⟩ :: liftL g xs (fun a ha => h a (List.Mem.tail _ ha))

theorem lift_val (g : QP) : ∀ (xs : List QP) (h : ∀ a, a ∈ xs → KElt g a), (liftL g xs h).map Subtype.val = xs
  | [], _ => rfl
  | x :: xs, h => congrArg (List.cons x) (lift_val g xs (fun a ha => h a (List.Mem.tail _ ha)))

/-- **evalK of canonical arguments is canonical.** -/
theorem evalK_K (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (p : IPoly) (xs : List QP)
    (h : ∀ a, a ∈ xs → KElt g a) : KElt g (evalK g p xs) := by
  have e := eval_val g n hg hg1 p (liftL g xs h)
  rw [lift_val g xs h] at e
  rw [← e]
  exact (evalG (kRing g n hg hg1).add (kRing g n hg hg1).mul (kRing g n hg hg1).zero (kRing g n hg hg1).one
    (kofIntK g n hg hg1) p (liftL g xs h)).2

/-- **Every value of a tuple at canonical arguments is canonical.** -/
theorem valAt_K (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (xs : List QP)
    (h : ∀ a, a ∈ xs → KElt g a) : ∀ (tup : List IPoly) (a : QP), a ∈ valAt g tup xs → KElt g a
  | [], _, ha => by
    have h0 : _ ∈ ([] : List QP) := ha
    nomatch h0
  | p :: tup, a, ha => by
    have ha' : a ∈ evalK g p xs :: valAt g tup xs := ha
    cases ha' with
    | head => exact evalK_K g n hg hg1 p xs h
    | tail _ h' => exact valAt_K g n hg hg1 xs h tup a h'

end ValK

#print axioms ValK.liftL
#print axioms ValK.lift_val
#print axioms ValK.evalK_K
#print axioms ValK.valAt_K
