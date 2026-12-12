/-
  bsd/KEval.lean — BSD goal T39F-E1c-1d (first piece): the evaluation evalK of an integer polynomial at canonical
  elements of ℚ[t]/(g) is the evaluation in the ring kRing (bsd/KCRing), read on the underlying lists. With it an
  identity proved by lib_ring over any commutative ring (the addition-law certificates bsd/AddLaw6, bsd/AddLaw9T)
  becomes an identity of evalK values.
    kofIntK          the integer c as an element of Kt g
    pow_val          (x^e).1 = powG (kmul g) (kone g) x.1 e
    mono_val         monomials, read on the lists
    fold_val, eval_val   evalG in kRing, read on the lists, is evalK
  Lean 4 core plus bsd/KCRing. Proofs by hand.
-/
import bsd.KCRing

namespace KEval
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- The integer c in Kt g. -/
def kofIntK (c : Int) : Kt g := ⟨kofInt g c, pmod_idem g n hg hg1 [qI c]⟩

theorem pow_val (x : Kt g) : ∀ e : Nat,
    (powG (kRing g n hg hg1).mul (kRing g n hg hg1).one x e).1 = powG (kmul g) (kone g) x.1 e
  | 0 => rfl
  | e + 1 => by
    show kmul g (powG (kRing g n hg hg1).mul (kRing g n hg hg1).one x e).1 x.1 = kmul g (powG (kmul g) (kone g) x.1 e) x.1
    rw [pow_val x e]

theorem mono_val : ∀ (es : List Nat) (xs : List (Kt g)),
    (monoG (kRing g n hg hg1).mul (kRing g n hg hg1).one es xs).1
      = monoG (kmul g) (kone g) es (xs.map Subtype.val)
  | e :: es, x :: xs => by
    show kmul g (powG (kRing g n hg hg1).mul (kRing g n hg hg1).one x e).1
        (monoG (kRing g n hg hg1).mul (kRing g n hg hg1).one es xs).1
      = kmul g (powG (kmul g) (kone g) x.1 e) (monoG (kmul g) (kone g) es (xs.map Subtype.val))
    rw [pow_val g n hg hg1 x e, mono_val es xs]
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem fold_val (xs : List (Kt g)) : ∀ (p : IPoly) (s : Kt g),
    (p.foldl (fun s m => (kRing g n hg hg1).add s
        ((kRing g n hg hg1).mul (kofIntK g n hg hg1 m.1) (monoG (kRing g n hg hg1).mul (kRing g n hg hg1).one m.2 xs))) s).1
      = p.foldl (fun s m => kadd g s (kmul g (kofInt g m.1) (monoG (kmul g) (kone g) m.2 (xs.map Subtype.val)))) s.1
  | [], _ => rfl
  | m :: p, s => by
    have e := fold_val xs p ((kRing g n hg hg1).add s
        ((kRing g n hg hg1).mul (kofIntK g n hg hg1 m.1) (monoG (kRing g n hg hg1).mul (kRing g n hg hg1).one m.2 xs)))
    refine e.trans ?_
    show p.foldl _ (kadd g s.1 (kmul g (kofInt g m.1) (monoG (kRing g n hg hg1).mul (kRing g n hg hg1).one m.2 xs).1)) = _
    rw [mono_val g n hg hg1 m.2 xs]
    rfl

/-- **evalK is evaluation in kRing.** -/
theorem eval_val (p : IPoly) (xs : List (Kt g)) :
    (evalG (kRing g n hg hg1).add (kRing g n hg hg1).mul (kRing g n hg hg1).zero (kRing g n hg hg1).one
      (kofIntK g n hg hg1) p xs).1 = evalK g p (xs.map Subtype.val) :=
  fold_val g n hg hg1 xs p (kRing g n hg hg1).zero

end

end KEval

#print axioms KEval.kofIntK
#print axioms KEval.pow_val
#print axioms KEval.mono_val
#print axioms KEval.fold_val
#print axioms KEval.eval_val
