/-
  lang/AbelDeg — LGL Shimura step, piece E5 (curve case: linear equivalence preserves the degree). For a divisor given
  as a signed list of points (lang/AbelSum), its degree with values in a ring, deg D = Σ ±1 (degR), is unchanged by
  every elementary move (mv_deg: chord, neg, zero, swap, congruence) and hence by linear equivalence (lin_deg). With
  lang/AbelWell and lang/AbelHom: the degree and the group-law sum are the two invariants of a class, and a divisor
  of degree 0 with sum O is equivalent to a divisor supported at O of degree 0.
    degR, tv, deg_cons, mv_deg, lin_deg
  Lean 4 core plus lang/AbelSum; proofs by hand (lib_ring), no axioms.
-/
import lang.AbelSum

namespace AbelDeg

open DetChain LibRing ChordGroup AbelSum

section
variable {R : Type} (K : CRing R)

/-- deg D = Σ ±1 in the ring. -/
def degR : List (Bool × Pt R) → R
  | [] => K.zero
  | (true, _) :: d => K.add (degR d) K.one
  | (false, _) :: d => K.add (degR d) (K.neg K.one)

theorem e_zero (x : R) : x = K.add (K.add x (K.neg K.one)) K.one := by lib_ring

theorem e_swap (x u v : R) : K.add (K.add x u) v = K.add (K.add x v) u := by lib_ring

theorem e_neg2 (x : R) : K.add x (K.neg K.one) = K.add (K.add (K.add x (K.neg K.one)) (K.neg K.one)) K.one := by
  lib_ring

/-- the signed contribution of one term. -/
def tv (x : Bool × Pt R) : R :=
  match x with
  | (true, _) => K.one
  | (false, _) => K.neg K.one

theorem deg_cons (x : Bool × Pt R) (d : List (Bool × Pt R)) : degR K (x :: d) = K.add (degR K d) (tv K x) := by
  obtain ⟨b, P⟩ := x
  cases b with
  | true => rfl
  | false => rfl

/-- **every move keeps the degree.** -/
theorem mv_deg (F : FD K) (a2 a4 : R) {d e : List (Bool × Pt R)} (m : Mv K F a2 a4 d e) : degR K d = degR K e := by
  induction m with
  | chord P Q d => rfl
  | neg P d =>
    show K.add (degR K d) (K.neg K.one) = K.add (K.add (K.add (degR K d) (K.neg K.one)) (K.neg K.one)) K.one
    exact e_neg2 K (degR K d)
  | zero d =>
    show degR K d = K.add (K.add (degR K d) (K.neg K.one)) K.one
    exact e_zero K (degR K d)
  | swap x y d =>
    rw [deg_cons K x (y :: d), deg_cons K y d, deg_cons K y (x :: d), deg_cons K x d]
    exact e_swap K (degR K d) (tv K y) (tv K x)
  | cons x _ ih =>
    rw [deg_cons K x, deg_cons K x, ih]

/-- **linear equivalence keeps the degree.** -/
theorem lin_deg (F : FD K) (a2 a4 : R) {d e : List (Bool × Pt R)} (l : Lin K F a2 a4 d e) : degR K d = degR K e := by
  induction l with
  | refl _ => rfl
  | step m _ ih => rw [mv_deg K F a2 a4 m, ih]

end

end AbelDeg

#print axioms AbelDeg.degR
#print axioms AbelDeg.tv
#print axioms AbelDeg.e_zero
#print axioms AbelDeg.e_swap
#print axioms AbelDeg.e_neg2
#print axioms AbelDeg.deg_cons
#print axioms AbelDeg.mv_deg
#print axioms AbelDeg.lin_deg
