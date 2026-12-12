/-
  stmt/clay/HaarLin — T45C-c1: the linear part of HaarOK SU2 haarSU2: haarSU2 adds (haar_add), scales (haar_smul)
  and is normalized (haar_norm).  momP and subst distribute over concatenation (momP_app, subst_app) and over
  scaling (momP_scale, msubst_scale).  Lean 4 core only, no axioms.
-/
import stmt.clay.HaarSU2
import stmt.clay.GaugeGrpLem

namespace Open.YangMillsC.HaarLin

open LibRat Open.YangMills Open.YangMillsC LibRing

theorem app_assoc {α : Type} : ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc a b c)

theorem momP_app : ∀ (p q : MP), momP (p ++ q) = addQ (momP p) (momP q)
  | [], q => by show momP q = ratR.add ratR.zero (momP q); lib_ring
  | (c, m) :: r, q => by
    show ratR.add (ratR.mul c (momMono m)) (momP (r ++ q)) =
      ratR.add (ratR.add (ratR.mul c (momMono m)) (momP r)) (momP q)
    rw [momP_app r q]
    show ratR.add (ratR.mul c (momMono m)) (ratR.add (momP r) (momP q)) = _
    lib_ring

theorem subst_app (s : Nat → MP) : ∀ (p q : MP), subst s (p ++ q) = subst s p ++ subst s q
  | [], _ => rfl
  | (c, m) :: r, q => by
    show mpAdd (mpScale c [] (substMono s m)) (subst s (r ++ q)) =
      mpAdd (mpScale c [] (substMono s m)) (subst s r) ++ subst s q
    rw [subst_app s r q]
    exact (app_assoc _ _ _).symm

theorem momP_scale (c : Q) : ∀ (p : MP), momP (mpScale c [] p) = mulQ c (momP p)
  | [] => by show ratR.zero = ratR.mul c ratR.zero; lib_ring
  | (d, n) :: r => by
    show ratR.add (ratR.mul (ratR.mul c d) (momMono n)) (momP (mpScale c [] r)) =
      ratR.mul c (ratR.add (ratR.mul d (momMono n)) (momP r))
    rw [momP_scale c r]
    show ratR.add (ratR.mul (ratR.mul c d) (momMono n)) (ratR.mul c (momP r)) = _
    lib_ring

theorem msubst_scale (s : Nat → MP) (c : Q) : ∀ (p : MP),
    momP (subst s (mpScale c [] p)) = mulQ c (momP (subst s p))
  | [] => by show ratR.zero = ratR.mul c ratR.zero; lib_ring
  | (d, n) :: r => by
    show momP (mpAdd (mpScale (mulQ c d) [] (substMono s n)) (subst s (mpScale c [] r))) =
      mulQ c (momP (mpAdd (mpScale d [] (substMono s n)) (subst s r)))
    unfold mpAdd
    rw [momP_app, momP_app, momP_scale, momP_scale, msubst_scale s c r]
    show ratR.add (ratR.mul (ratR.mul c d) (momP (substMono s n))) (ratR.mul c (momP (subst s r))) =
      ratR.mul c (ratR.add (ratR.mul d (momP (substMono s n))) (momP (subst s r)))
    lib_ring

/-- **haarSU2 adds** -/
theorem haar_add (p q : MP) : haarSU2 (mpAdd p q) = addQ (haarSU2 p) (haarSU2 q) := by
  unfold haarSU2 mpAdd
  rw [subst_app, momP_app]

/-- **haarSU2 scales** -/
theorem haar_smul (c : Q) (p : MP) : haarSU2 (mpScale c [] p) = mulQ c (haarSU2 p) := msubst_scale quatSub c p

/-- **haarSU2 is normalized** -/
theorem haar_norm : haarSU2 (mpC oneQ) = oneQ := rfl

end Open.YangMillsC.HaarLin

#print axioms Open.YangMillsC.HaarLin.app_assoc
#print axioms Open.YangMillsC.HaarLin.momP_app
#print axioms Open.YangMillsC.HaarLin.subst_app
#print axioms Open.YangMillsC.HaarLin.momP_scale
#print axioms Open.YangMillsC.HaarLin.msubst_scale
#print axioms Open.YangMillsC.HaarLin.haar_add
#print axioms Open.YangMillsC.HaarLin.haar_smul
#print axioms Open.YangMillsC.HaarLin.haar_norm
