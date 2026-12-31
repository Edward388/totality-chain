/-
  ym/HalfOb — T45, CL1-b3 (Band0, region of BandP, step 47m-15u): the orthogonal system of a twisted ring of length 2^j over the rational numbers.
  A complex field on X has its values on X ⊕ X (real parts | imaginary parts); the ring of twice the length has the places X ⊕ X.
    fT, fR   the transform of ym/TwCirc on such fields and its inverse, for z = c + i s
    half     **they form an orthogonal system with λ = 2 if c² + s² = 1**
    Tr       a tree of depth j with one point of the unit circle at each branching and one at each end
    full     **the repeated transform is an orthogonal system with λ = 2^j**
  The form of the differences in this system is not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.OrthSys

namespace HalfOb

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys

/-- one half -/
def hf : Q := invQ (ratR.add ratR.one ratR.one)

theorem hf_e : ratR.add hf hf = ratR.one := by
  have n : ratR.add ratR.one ratR.one ≠ ratR.zero := fun e => by
    have p := UVRec.nn_add ratR ratO _ _ (GaussPos.one_nn ratR ratO) (GaussPos.one_nn ratR ratO)
    have q : ratO.le ratR.one ratR.zero := UVRec.of_cert ratR ratO _ _ _ (GaussPos.one_nn ratR ratO) (by
      have a : ratR.add ratR.zero (ratR.neg ratR.one) = ratR.add (ratR.add ratR.one ratR.one) (ratR.neg ratR.one) := by rw [e]
      exact a.trans (by lib_ring))
    exact HaarGenS.one_ne (ratO.le_antisymm _ _ q (GaussPos.one_nn ratR ratO))
  have i : ratR.mul (ratR.add ratR.one ratR.one) (invQ (ratR.add ratR.one ratR.one)) = ratR.one := mul_invQ _ n
  have e : ratR.add hf hf = ratR.mul (ratR.add ratR.one ratR.one) (invQ (ratR.add ratR.one ratR.one)) := by
    unfold hf
    generalize invQ (ratR.add ratR.one ratR.one) = v
    lib_ring
  exact e.trans i

section
variable {X : Type} (c s : Q)

def fT (f : Sum (Sum X X) (Sum X X) → Q) : Sum (Sum X X) (Sum X X) → Q
  | Sum.inl (Sum.inl x) => ratR.add (f (Sum.inl (Sum.inl x))) (ratR.mul ratR.one (ratR.add (ratR.mul c (f (Sum.inl (Sum.inr x)))) (ratR.mul s (f (Sum.inr (Sum.inr x))))))
  | Sum.inl (Sum.inr x) => ratR.add (f (Sum.inr (Sum.inl x))) (ratR.mul ratR.one (ratR.add (ratR.mul c (f (Sum.inr (Sum.inr x)))) (ratR.neg (ratR.mul s (f (Sum.inl (Sum.inr x)))))))
  | Sum.inr (Sum.inl x) => ratR.add (f (Sum.inl (Sum.inl x))) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (f (Sum.inl (Sum.inr x)))) (ratR.mul s (f (Sum.inr (Sum.inr x))))))
  | Sum.inr (Sum.inr x) => ratR.add (f (Sum.inr (Sum.inl x))) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (f (Sum.inr (Sum.inr x)))) (ratR.neg (ratR.mul s (f (Sum.inl (Sum.inr x)))))))

def fR (g : Sum (Sum X X) (Sum X X) → Q) : Sum (Sum X X) (Sum X X) → Q
  | Sum.inl (Sum.inl x) => ratR.mul hf (ratR.add (g (Sum.inl (Sum.inl x))) (g (Sum.inr (Sum.inl x))))
  | Sum.inl (Sum.inr x) => ratR.mul hf (ratR.add (ratR.mul c (ratR.add (g (Sum.inl (Sum.inl x))) (ratR.neg (g (Sum.inr (Sum.inl x)))))) (ratR.neg (ratR.mul s (ratR.add (g (Sum.inl (Sum.inr x))) (ratR.neg (g (Sum.inr (Sum.inr x))))))))
  | Sum.inr (Sum.inl x) => ratR.mul hf (ratR.add (g (Sum.inl (Sum.inr x))) (g (Sum.inr (Sum.inr x))))
  | Sum.inr (Sum.inr x) => ratR.mul hf (ratR.add (ratR.mul c (ratR.add (g (Sum.inl (Sum.inr x))) (ratR.neg (g (Sum.inr (Sum.inr x)))))) (ratR.mul s (ratR.add (g (Sum.inl (Sum.inl x))) (ratR.neg (g (Sum.inr (Sum.inl x)))))))

theorem ln_T : Ln (fT (X := X) c s) :=
  ⟨fun f g e k => by
    cases k with
    | inl k => cases k with
      | inl x => show ratR.add (f (Sum.inl (Sum.inl x))) (ratR.mul ratR.one (ratR.add (ratR.mul c (f (Sum.inl (Sum.inr x)))) (ratR.mul s (f (Sum.inr (Sum.inr x)))))) = ratR.add (g (Sum.inl (Sum.inl x))) (ratR.mul ratR.one (ratR.add (ratR.mul c (g (Sum.inl (Sum.inr x)))) (ratR.mul s (g (Sum.inr (Sum.inr x)))))); rw [e, e, e]
      | inr x => show ratR.add (f (Sum.inr (Sum.inl x))) (ratR.mul ratR.one (ratR.add (ratR.mul c (f (Sum.inr (Sum.inr x)))) (ratR.neg (ratR.mul s (f (Sum.inl (Sum.inr x))))))) = ratR.add (g (Sum.inr (Sum.inl x))) (ratR.mul ratR.one (ratR.add (ratR.mul c (g (Sum.inr (Sum.inr x)))) (ratR.neg (ratR.mul s (g (Sum.inl (Sum.inr x))))))); rw [e, e, e]
    | inr k => cases k with
      | inl x => show ratR.add (f (Sum.inl (Sum.inl x))) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (f (Sum.inl (Sum.inr x)))) (ratR.mul s (f (Sum.inr (Sum.inr x)))))) = ratR.add (g (Sum.inl (Sum.inl x))) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (g (Sum.inl (Sum.inr x)))) (ratR.mul s (g (Sum.inr (Sum.inr x)))))); rw [e, e, e]
      | inr x => show ratR.add (f (Sum.inr (Sum.inl x))) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (f (Sum.inr (Sum.inr x)))) (ratR.neg (ratR.mul s (f (Sum.inl (Sum.inr x))))))) = ratR.add (g (Sum.inr (Sum.inl x))) (ratR.mul (ratR.neg ratR.one) (ratR.add (ratR.mul c (g (Sum.inr (Sum.inr x)))) (ratR.neg (ratR.mul s (g (Sum.inl (Sum.inr x))))))); rw [e, e, e],
   fun t f g k => by
    cases k with
    | inl k => cases k with
      | inl x => unfold fT; dsimp only; lib_ring
      | inr x => unfold fT; dsimp only; lib_ring
    | inr k => cases k with
      | inl x => unfold fT; dsimp only; lib_ring
      | inr x => unfold fT; dsimp only; lib_ring⟩

theorem ln_R : Ln (fR (X := X) c s) :=
  ⟨fun f g e k => by
    cases k with
    | inl k => cases k with
      | inl x => unfold fR; dsimp only; rw [e, e]
      | inr x => unfold fR; dsimp only; rw [e (Sum.inl (Sum.inl x)), e (Sum.inr (Sum.inl x)), e (Sum.inl (Sum.inr x)), e (Sum.inr (Sum.inr x))]
    | inr k => cases k with
      | inl x => unfold fR; dsimp only; rw [e, e]
      | inr x => unfold fR; dsimp only; rw [e (Sum.inl (Sum.inl x)), e (Sum.inr (Sum.inl x)), e (Sum.inl (Sum.inr x)), e (Sum.inr (Sum.inr x))],
   fun t f g k => by
    cases k with
    | inl k => cases k with
      | inl x => unfold fR; dsimp only; lib_ring
      | inr x => unfold fR; dsimp only; lib_ring
    | inr k => cases k with
      | inl x => unfold fR; dsimp only; lib_ring
      | inr x => unfold fR; dsimp only; lib_ring⟩

variable (h : ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one)

/-- a number written with h and 2 hf = 1 -/
theorem nf (k v p : Q) (h : k = ratR.one) (hv : ratR.add v v = ratR.one) (q r : Q) (e : ratR.add q (ratR.neg p) = ratR.add (ratR.mul (ratR.add (ratR.add v v) (ratR.neg ratR.one)) p) (ratR.mul (ratR.add k (ratR.neg ratR.one)) r)) : q = p := by
  rw [h, hv] at e
  refine TwCirc.eq_of_sub _ _ (e.trans ?_)
  lib_ring

include h in
theorem tr_ (g : Sum (Sum X X) (Sum X X) → Q) (k : Sum (Sum X X) (Sum X X)) : fT c s (fR c s g) k = g k := by
  have hv0 := hf_e
  cases k with
  | inl k => cases k with
    | inl x =>
      unfold fT fR
      dsimp only
      generalize g (Sum.inl (Sum.inl x)) = g0
      generalize g (Sum.inl (Sum.inr x)) = g1
      generalize g (Sum.inr (Sum.inl x)) = g2
      generalize g (Sum.inr (Sum.inr x)) = g3
      generalize hf = v at hv0 ⊢
      refine nf _ v _ h hv0 _ (ratR.mul v (ratR.add g0 (ratR.neg g2))) ?_
      lib_ring
    | inr x =>
      unfold fT fR
      dsimp only
      generalize g (Sum.inl (Sum.inl x)) = g0
      generalize g (Sum.inl (Sum.inr x)) = g1
      generalize g (Sum.inr (Sum.inl x)) = g2
      generalize g (Sum.inr (Sum.inr x)) = g3
      generalize hf = v at hv0 ⊢
      refine nf _ v _ h hv0 _ (ratR.mul v (ratR.add g1 (ratR.neg g3))) ?_
      lib_ring
  | inr k => cases k with
    | inl x =>
      unfold fT fR
      dsimp only
      generalize g (Sum.inl (Sum.inl x)) = g0
      generalize g (Sum.inl (Sum.inr x)) = g1
      generalize g (Sum.inr (Sum.inl x)) = g2
      generalize g (Sum.inr (Sum.inr x)) = g3
      generalize hf = v at hv0 ⊢
      refine nf _ v _ h hv0 _ (ratR.mul v (ratR.add g2 (ratR.neg g0))) ?_
      lib_ring
    | inr x =>
      unfold fT fR
      dsimp only
      generalize g (Sum.inl (Sum.inl x)) = g0
      generalize g (Sum.inl (Sum.inr x)) = g1
      generalize g (Sum.inr (Sum.inl x)) = g2
      generalize g (Sum.inr (Sum.inr x)) = g3
      generalize hf = v at hv0 ⊢
      refine nf _ v _ h hv0 _ (ratR.mul v (ratR.add g3 (ratR.neg g1))) ?_
      lib_ring

include h in
theorem rt_ (f : Sum (Sum X X) (Sum X X) → Q) (k : Sum (Sum X X) (Sum X X)) : fR c s (fT c s f) k = f k := by
  have hv0 := hf_e
  cases k with
  | inl k => cases k with
    | inl x =>
      unfold fT fR
      dsimp only
      generalize f (Sum.inl (Sum.inl x)) = f0
      generalize f (Sum.inl (Sum.inr x)) = f1
      generalize f (Sum.inr (Sum.inl x)) = f2
      generalize f (Sum.inr (Sum.inr x)) = f3
      generalize hf = v at hv0 ⊢
      refine nf _ v _ h hv0 _ ratR.zero ?_
      lib_ring
    | inr x =>
      unfold fT fR
      dsimp only
      generalize f (Sum.inl (Sum.inl x)) = f0
      generalize f (Sum.inl (Sum.inr x)) = f1
      generalize f (Sum.inr (Sum.inl x)) = f2
      generalize f (Sum.inr (Sum.inr x)) = f3
      generalize hf = v at hv0 ⊢
      refine nf _ v _ h hv0 _ (ratR.mul (ratR.add v v) f1) ?_
      lib_ring
  | inr k => cases k with
    | inl x =>
      unfold fT fR
      dsimp only
      generalize f (Sum.inl (Sum.inl x)) = f0
      generalize f (Sum.inl (Sum.inr x)) = f1
      generalize f (Sum.inr (Sum.inl x)) = f2
      generalize f (Sum.inr (Sum.inr x)) = f3
      generalize hf = v at hv0 ⊢
      refine nf _ v _ h hv0 _ ratR.zero ?_
      lib_ring
    | inr x =>
      unfold fT fR
      dsimp only
      generalize f (Sum.inl (Sum.inl x)) = f0
      generalize f (Sum.inl (Sum.inr x)) = f1
      generalize f (Sum.inr (Sum.inl x)) = f2
      generalize f (Sum.inr (Sum.inr x)) = f3
      generalize hf = v at hv0 ⊢
      refine nf _ v _ h hv0 _ (ratR.mul (ratR.add v v) f3) ?_
      lib_ring

include h in
/-- **the halving is an orthogonal system** -/
theorem half {t : (X → Q) → Q} (ht : Sm t) : Ob (sd (sd t t) (sd t t)) (sd (sd t t) (sd t t)) (fT c s) (fR c s) (ratR.add ratR.one ratR.one) := by
  refine ⟨ln_T c s, ln_R c s, tr_ c s h, rt_ c s h, fun f g => ?_⟩
  have hv0 := hf_e
  unfold sd
  rw [← ht.ad, ← ht.ad, ← ht.ad, ← ht.ad, ← ht.ad, ← ht.ad, ← ht.ml]
  refine ht.ex _ _ (fun x => ?_)
  unfold fT fR
  dsimp only
  generalize f (Sum.inl (Sum.inl x)) = f0
  generalize f (Sum.inl (Sum.inr x)) = f1
  generalize f (Sum.inr (Sum.inl x)) = f2
  generalize f (Sum.inr (Sum.inr x)) = f3
  generalize g (Sum.inl (Sum.inl x)) = g0
  generalize g (Sum.inl (Sum.inr x)) = g1
  generalize g (Sum.inr (Sum.inl x)) = g2
  generalize g (Sum.inr (Sum.inr x)) = g3
  generalize hf = v at hv0 ⊢
  refine (nf ratR.one v _ rfl hv0 _ ratR.zero ?_).symm
  lib_ring
end

/-! ## all scales -/

/-- a tree of points of the unit circle -/
inductive Tr : Nat → Type
  | en : Q → Q → Tr 0
  | br {j : Nat} : Q → Q → Tr j → Tr j → Tr (j + 1)

/-- the places of a ring of length 2^j -/
def Pt : Nat → Type
  | 0 => Unit
  | j + 1 => Sum (Pt j) (Pt j)

def ps : (j : Nat) → (Pt j → Q) → Q
  | 0, f => f ()
  | j + 1, f => sd (ps j) (ps j) f

theorem ps_sm : ∀ j, Sm (ps j)
  | 0 => ⟨fun _ _ h => h (), fun _ _ => rfl, fun _ _ => rfl⟩
  | j + 1 => sm_d (ps_sm j) (ps_sm j)

/-- the modes -/
def Md : Nat → Type
  | 0 => Sum Unit Unit
  | j + 1 => Sum (Md j) (Md j)

def ks : (j : Nat) → (Md j → Q) → Q
  | 0, f => sd (ps 0) (ps 0) f
  | j + 1, f => sd (ks j) (ks j) f

theorem ks_sm : ∀ j, Sm (ks j)
  | 0 => sm_d (ps_sm 0) (ps_sm 0)
  | j + 1 => sm_d (ks_sm j) (ks_sm j)

/-- all points of the tree lie on the circle -/
def On : {j : Nat} → Tr j → Prop
  | _, Tr.en c s => ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one
  | _, Tr.br c s l r => ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one ∧ On l ∧ On r

def pT : {j : Nat} → Tr j → (Sum (Pt j) (Pt j) → Q) → Md j → Q
  | _, Tr.en _ _ => fun f => f
  | _, Tr.br c s l r => fun f => jn (pT l) (pT r) (fT c s f)

def pR : {j : Nat} → Tr j → (Md j → Q) → Sum (Pt j) (Pt j) → Q
  | _, Tr.en _ _ => fun f => f
  | _, Tr.br c s l r => fun g => fR c s (jn (pR l) (pR r) g)

def l2 : Nat → Q
  | 0 => ratR.one
  | j + 1 => ratR.mul (l2 j) (ratR.add ratR.one ratR.one)

/-- **the orthogonal system of the ring** -/
theorem full : ∀ {j : Nat} (t : Tr j), On t → Ob (sd (ps j) (ps j)) (ks j) (pT t) (pR t) (l2 j)
  | _, Tr.en _ _, _ => idn
  | _, Tr.br (j := j) c s l r, h => by
    have a := half c s h.1 (ps_sm j)
    have b := dsum (full l h.2.1) (full r h.2.2)
    have d := comp a b
    exact d

end HalfOb
#print axioms HalfOb.hf_e
#print axioms HalfOb.ln_T
#print axioms HalfOb.ln_R
#print axioms HalfOb.nf
#print axioms HalfOb.tr_
#print axioms HalfOb.rt_
#print axioms HalfOb.half
#print axioms HalfOb.ps_sm
#print axioms HalfOb.ks_sm
#print axioms HalfOb.full
