/-
  ym/LatHodge — T45, CL1-b3 (Band0, region of BandP, step 47m-15p): the curl and the divergence of a field on a periodic lattice.
  s_0, …, s_3 are commuting shifts of the sites with the inverses r_0, …, r_3 and sm is a sum over the sites which the shifts do not change (HYPOTHESES; for a box
  these are the unit steps and the sum over all sites).  A_i(x) is the field on the link from x in the direction i.
    pair     Σ (curl A)_ij² + 2 Σ (d_i A_i)(d_j A_j) = Σ (∂_i A_j)² + Σ (∂_j A_i)², where d_i a(x) = a(x) − a(x − i)
    hodge    **Σ_{i<j} |(curl A)_ij|² + |d*A|² = Σ_{i,j} |∂_j A_i|²**, four copies of the form of the scalar Laplacian
    cu_g     the curl of B + dφ is that of B
    dv_g     the divergence of B + dφ is d*B + Δφ
    split    so **Σ |curl (B + dφ)|² + |d*(B + dφ)|² = Σ |curl B|² + |d*B + Δφ|²**, the identity asked for by ym/GaugePiv.gauge
  The value at the root, the constant fields and the numbering of the links are not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GaugePiv

namespace LatHodge

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing

def sq (a : Q) : Q := ratR.mul a a

section
variable {X : Type} (s r : Nat → X → X)

/-- the difference in the direction j -/
def gd (j : Nat) (a : X → Q) (x : X) : Q := ratR.add (a (s j x)) (ratR.neg (a x))

/-- the backward difference -/
def bd (i : Nat) (a : X → Q) (x : X) : Q := ratR.add (a x) (ratR.neg (a (r i x)))

def cu (A : Nat → X → Q) (i j : Nat) (x : X) : Q := ratR.add (gd s i (A j) x) (ratR.neg (gd s j (A i) x))

def dv (A : Nat → X → Q) (x : X) : Q := (ratR.add (bd r 0 (A 0) x) (ratR.add (bd r 1 (A 1) x) (ratR.add (bd r 2 (A 2) x) (bd r 3 (A 3) x))))

/-- B + dφ -/
def gg (B : Nat → X → Q) (φ : X → Q) (i : Nat) (x : X) : Q := ratR.add (B i x) (gd s i φ x)

/-- the Laplacian -/
def lp (φ : X → Q) (x : X) : Q := dv r (fun i => gd s i φ) x

variable (cm : ∀ i j x, s i (s j x) = s j (s i x)) (rs : ∀ i x, r i (s i x) = x)

include cm in
theorem cu_g (B : Nat → X → Q) (φ : X → Q) (i j : Nat) (x : X) : cu s (gg s B φ) i j x = cu s B i j x := by
  unfold cu gg gd
  dsimp only
  rw [cm i j x]
  generalize φ (s j (s i x)) = a
  generalize φ (s i x) = b
  generalize φ (s j x) = c
  generalize φ x = d
  generalize B j (s i x) = e
  generalize B i (s j x) = f
  generalize B j x = g
  generalize B i x = h
  lib_ring

theorem dv_g (B : Nat → X → Q) (φ : X → Q) (x : X) : dv r (gg s B φ) x = ratR.add (dv r B x) (lp s r φ x) := by
  have e : ∀ i, bd r i (gg s B φ i) x = ratR.add (bd r i (B i) x) (bd r i (gd s i φ) x) := fun i => by
    unfold bd gg
    generalize gd s i φ x = a
    generalize gd s i φ (r i x) = b
    generalize B i x = c
    generalize B i (r i x) = d
    lib_ring
  unfold lp dv
  rw [e 0, e 1, e 2, e 3]
  dsimp only
  generalize bd r 0 (B 0) x = a0
  generalize bd r 0 (gd s 0 φ) x = b0
  generalize bd r 1 (B 1) x = a1
  generalize bd r 1 (gd s 1 φ) x = b1
  generalize bd r 2 (B 2) x = a2
  generalize bd r 2 (gd s 2 φ) x = b2
  generalize bd r 3 (B 3) x = a3
  generalize bd r 3 (gd s 3 φ) x = b3
  lib_ring

variable (sm : (X → Q) → Q) (ex : ∀ f g : X → Q, (∀ x, f x = g x) → sm f = sm g) (ad : ∀ f g : X → Q, sm (fun x => ratR.add (f x) (g x)) = ratR.add (sm f) (sm g))
  (ml : ∀ (c : Q) (f : X → Q), sm (fun x => ratR.mul c (f x)) = ratR.mul c (sm f)) (iv : ∀ (i : Nat) (f : X → Q), sm (fun x => f (s i x)) = sm f)

include ex ad ml in
/-- a combination of four sums -/
theorem four (f a b c d : X → Q) (h : ∀ x, f x = ratR.add (ratR.add (a x) (ratR.neg (b x))) (ratR.add (ratR.neg (c x)) (d x))) :
    sm f = ratR.add (ratR.add (sm a) (ratR.neg (sm b))) (ratR.add (ratR.neg (sm c)) (sm d)) := by
  have n : ∀ g : X → Q, sm (fun x => ratR.neg (g x)) = ratR.neg (sm g) := fun g => by
    rw [ex (fun x => ratR.neg (g x)) (fun x => ratR.mul (ratR.neg ratR.one) (g x)) (fun x => by lib_ring), ml]
    generalize sm g = z
    lib_ring
  rw [ex f _ h, ad (fun x => ratR.add (a x) (ratR.neg (b x))) (fun x => ratR.add (ratR.neg (c x)) (d x)), ad a (fun x => ratR.neg (b x)), ad (fun x => ratR.neg (c x)) d, n, n]

include cm rs ex ad ml iv in
/-- the mixed products of the curl and of the divergence -/
theorem mix (a b : X → Q) (i j : Nat) : sm (fun x => ratR.mul (gd s i a x) (gd s j b x)) = sm (fun x => ratR.mul (bd r i b x) (bd r j a x)) := by
  rw [four sm ex ad ml (fun x => ratR.mul (gd s i a x) (gd s j b x)) (fun x => ratR.mul (a (s i x)) (b (s j x))) (fun x => ratR.mul (a (s i x)) (b x)) (fun x => ratR.mul (a x) (b (s j x))) (fun x => ratR.mul (a x) (b x)) (fun x => by
      unfold gd
      lib_ring),
    four sm ex ad ml (fun x => ratR.mul (bd r i b x) (bd r j a x)) (fun x => ratR.mul (b (r i x)) (a (r j x))) (fun x => ratR.mul (b (r i x)) (a x)) (fun x => ratR.mul (b x) (a (r j x))) (fun x => ratR.mul (b x) (a x)) (fun x => by
      unfold bd
      lib_ring)]
  have e1 : sm (fun x => ratR.mul (b (r i x)) (a (r j x))) = sm (fun x => ratR.mul (a (s i x)) (b (s j x))) := by
    rw [← iv i, ← iv j]
    refine ex _ _ (fun x => ?_)
    rw [rs, cm i j x, rs, ratR.mul_comm]
  have e2 : sm (fun x => ratR.mul (b (r i x)) (a x)) = sm (fun x => ratR.mul (a (s i x)) (b x)) := by
    rw [← iv i]
    refine ex _ _ (fun x => ?_)
    rw [rs, ratR.mul_comm]
  have e3 : sm (fun x => ratR.mul (b x) (a (r j x))) = sm (fun x => ratR.mul (a x) (b (s j x))) := by
    rw [← iv j]
    refine ex _ _ (fun x => ?_)
    rw [rs, ratR.mul_comm]
  rw [e1, e2, e3, ex (fun x => ratR.mul (b x) (a x)) (fun x => ratR.mul (a x) (b x)) (fun x => ratR.mul_comm _ _)]

include cm rs ex ad ml iv in
theorem pair (A : Nat → X → Q) (i j : Nat) : ratR.add (sm (fun x => sq (cu s A i j x))) (ratR.mul (ratR.add ratR.one ratR.one) (sm (fun x => ratR.mul (bd r i (A i) x) (bd r j (A j) x)))) =
    ratR.add (sm (fun x => sq (gd s i (A j) x))) (sm (fun x => sq (gd s j (A i) x))) := by
  rw [← mix s r cm rs sm ex ad ml iv (A j) (A i) i j, ← ml, ← ad, ← ad]
  refine ex _ _ (fun x => ?_)
  unfold sq cu
  generalize gd s i (A j) x = a
  generalize gd s j (A i) x = b
  lib_ring

include rs ex iv in
theorem own (a : X → Q) (i : Nat) : sm (fun x => sq (bd r i a x)) = sm (fun x => sq (gd s i a x)) := by
  rw [← iv i]
  refine ex _ _ (fun x => ?_)
  unfold bd gd
  rw [rs]

/-- the curls and the divergence -/
def tot (A : Nat → X → Q) : Q := ratR.add (ratR.add (sm (fun x => sq (cu s A 0 1 x))) (ratR.add (sm (fun x => sq (cu s A 0 2 x))) (ratR.add (sm (fun x => sq (cu s A 0 3 x))) (ratR.add (sm (fun x => sq (cu s A 1 2 x))) (ratR.add (sm (fun x => sq (cu s A 1 3 x))) (sm (fun x => sq (cu s A 2 3 x)))))))) (sm (fun x => sq (dv r A x)))

set_option maxHeartbeats 4000000 in
include cm rs ex ad ml iv in
/-- **four copies of the scalar form** -/
theorem hodge (A : Nat → X → Q) : tot s r sm A = (ratR.add (ratR.add (sm (fun x => sq (gd s 0 (A 0) x))) (ratR.add (sm (fun x => sq (gd s 1 (A 0) x))) (ratR.add (sm (fun x => sq (gd s 2 (A 0) x))) (sm (fun x => sq (gd s 3 (A 0) x)))))) (ratR.add (ratR.add (sm (fun x => sq (gd s 0 (A 1) x))) (ratR.add (sm (fun x => sq (gd s 1 (A 1) x))) (ratR.add (sm (fun x => sq (gd s 2 (A 1) x))) (sm (fun x => sq (gd s 3 (A 1) x)))))) (ratR.add (ratR.add (sm (fun x => sq (gd s 0 (A 2) x))) (ratR.add (sm (fun x => sq (gd s 1 (A 2) x))) (ratR.add (sm (fun x => sq (gd s 2 (A 2) x))) (sm (fun x => sq (gd s 3 (A 2) x)))))) (ratR.add (sm (fun x => sq (gd s 0 (A 3) x))) (ratR.add (sm (fun x => sq (gd s 1 (A 3) x))) (ratR.add (sm (fun x => sq (gd s 2 (A 3) x))) (sm (fun x => sq (gd s 3 (A 3) x))))))))) := by
  have d : sm (fun x => sq (dv r A x)) = ratR.add (ratR.add (sm (fun x => sq (gd s 0 (A 0) x))) (ratR.add (sm (fun x => sq (gd s 1 (A 1) x))) (ratR.add (sm (fun x => sq (gd s 2 (A 2) x))) (sm (fun x => sq (gd s 3 (A 3) x)))))) (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (sm (fun x => ratR.mul (bd r 0 (A 0) x) (bd r 1 (A 1) x)))) (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (sm (fun x => ratR.mul (bd r 0 (A 0) x) (bd r 2 (A 2) x)))) (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (sm (fun x => ratR.mul (bd r 0 (A 0) x) (bd r 3 (A 3) x)))) (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (sm (fun x => ratR.mul (bd r 1 (A 1) x) (bd r 2 (A 2) x)))) (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (sm (fun x => ratR.mul (bd r 1 (A 1) x) (bd r 3 (A 3) x)))) (ratR.mul (ratR.add ratR.one ratR.one) (sm (fun x => ratR.mul (bd r 2 (A 2) x) (bd r 3 (A 3) x))))))))) := by
    rw [← own s r rs sm ex iv (A 0) 0, ← own s r rs sm ex iv (A 1) 1, ← own s r rs sm ex iv (A 2) 2, ← own s r rs sm ex iv (A 3) 3]
    simp only [← ml, ← ad]
    refine ex _ _ (fun x => ?_)
    unfold sq dv
    generalize bd r 0 (A 0) x = a0
    generalize bd r 1 (A 1) x = a1
    generalize bd r 2 (A 2) x = a2
    generalize bd r 3 (A 3) x = a3
    lib_ring
  unfold tot
  rw [d]
  have p01 := pair s r cm rs sm ex ad ml iv A 0 1
  have p02 := pair s r cm rs sm ex ad ml iv A 0 2
  have p03 := pair s r cm rs sm ex ad ml iv A 0 3
  have p12 := pair s r cm rs sm ex ad ml iv A 1 2
  have p13 := pair s r cm rs sm ex ad ml iv A 1 3
  have p23 := pair s r cm rs sm ex ad ml iv A 2 3
  generalize sm (fun x => ratR.mul (bd r 0 (A 0) x) (bd r 1 (A 1) x)) = m01 at p01 ⊢
  generalize sm (fun x => sq (cu s A 0 1 x)) = c01 at p01 ⊢
  generalize sm (fun x => ratR.mul (bd r 0 (A 0) x) (bd r 2 (A 2) x)) = m02 at p02 ⊢
  generalize sm (fun x => sq (cu s A 0 2 x)) = c02 at p02 ⊢
  generalize sm (fun x => ratR.mul (bd r 0 (A 0) x) (bd r 3 (A 3) x)) = m03 at p03 ⊢
  generalize sm (fun x => sq (cu s A 0 3 x)) = c03 at p03 ⊢
  generalize sm (fun x => ratR.mul (bd r 1 (A 1) x) (bd r 2 (A 2) x)) = m12 at p12 ⊢
  generalize sm (fun x => sq (cu s A 1 2 x)) = c12 at p12 ⊢
  generalize sm (fun x => ratR.mul (bd r 1 (A 1) x) (bd r 3 (A 3) x)) = m13 at p13 ⊢
  generalize sm (fun x => sq (cu s A 1 3 x)) = c13 at p13 ⊢
  generalize sm (fun x => ratR.mul (bd r 2 (A 2) x) (bd r 3 (A 3) x)) = m23 at p23 ⊢
  generalize sm (fun x => sq (cu s A 2 3 x)) = c23 at p23 ⊢
  generalize sm (fun x => sq (gd s 0 (A 0) x)) = g00
  generalize sm (fun x => sq (gd s 1 (A 0) x)) = g01 at p01 ⊢
  generalize sm (fun x => sq (gd s 2 (A 0) x)) = g02 at p02 ⊢
  generalize sm (fun x => sq (gd s 3 (A 0) x)) = g03 at p03 ⊢
  generalize sm (fun x => sq (gd s 0 (A 1) x)) = g10 at p01 ⊢
  generalize sm (fun x => sq (gd s 1 (A 1) x)) = g11
  generalize sm (fun x => sq (gd s 2 (A 1) x)) = g12 at p12 ⊢
  generalize sm (fun x => sq (gd s 3 (A 1) x)) = g13 at p13 ⊢
  generalize sm (fun x => sq (gd s 0 (A 2) x)) = g20 at p02 ⊢
  generalize sm (fun x => sq (gd s 1 (A 2) x)) = g21 at p12 ⊢
  generalize sm (fun x => sq (gd s 2 (A 2) x)) = g22
  generalize sm (fun x => sq (gd s 3 (A 2) x)) = g23 at p23 ⊢
  generalize sm (fun x => sq (gd s 0 (A 3) x)) = g30 at p03 ⊢
  generalize sm (fun x => sq (gd s 1 (A 3) x)) = g31 at p13 ⊢
  generalize sm (fun x => sq (gd s 2 (A 3) x)) = g32 at p23 ⊢
  generalize sm (fun x => sq (gd s 3 (A 3) x)) = g33
  refine Eq.trans (b := ratR.add (ratR.add g00 (ratR.add g11 (ratR.add g22 g33))) (ratR.add (ratR.add c01 (ratR.mul (ratR.add ratR.one ratR.one) m01)) (ratR.add (ratR.add c02 (ratR.mul (ratR.add ratR.one ratR.one) m02)) (ratR.add (ratR.add c03 (ratR.mul (ratR.add ratR.one ratR.one) m03)) (ratR.add (ratR.add c12 (ratR.mul (ratR.add ratR.one ratR.one) m12)) (ratR.add (ratR.add c13 (ratR.mul (ratR.add ratR.one ratR.one) m13)) (ratR.add c23 (ratR.mul (ratR.add ratR.one ratR.one) m23)))))))) (by lib_ring) ?_
  rw [p01, p02, p03, p12, p13, p23]
  lib_ring

include cm ex in
/-- **the gauge part splits off** -/
theorem split (B : Nat → X → Q) (φ : X → Q) : tot s r sm (gg s B φ) = ratR.add (ratR.add (sm (fun x => sq (cu s B 0 1 x))) (ratR.add (sm (fun x => sq (cu s B 0 2 x))) (ratR.add (sm (fun x => sq (cu s B 0 3 x))) (ratR.add (sm (fun x => sq (cu s B 1 2 x))) (ratR.add (sm (fun x => sq (cu s B 1 3 x))) (sm (fun x => sq (cu s B 2 3 x)))))))) (sm (fun x => sq (ratR.add (dv r B x) (lp s r φ x)))) := by
  have e : ∀ i j, sm (fun x => sq (cu s (gg s B φ) i j x)) = sm (fun x => sq (cu s B i j x)) := fun i j => ex _ _ (fun x => congrArg sq (cu_g s cm B φ i j x))
  unfold tot
  rw [e 0 1, e 0 2, e 0 3, e 1 2, e 1 3, e 2 3, ex (fun x => sq (dv r (gg s B φ) x)) _ (fun x => congrArg sq (dv_g s r B φ x))]
end

end LatHodge
#print axioms LatHodge.cu_g
#print axioms LatHodge.dv_g
#print axioms LatHodge.four
#print axioms LatHodge.mix
#print axioms LatHodge.pair
#print axioms LatHodge.own
#print axioms LatHodge.hodge
#print axioms LatHodge.split
