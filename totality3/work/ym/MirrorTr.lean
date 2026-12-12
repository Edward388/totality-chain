/-
  ym/MirrorTr — T45C-g7d step 3b: the reflection of a time-like plaquette has the Re tr of the mirror plaquette.
  With a = U_{w,0}, b = U_{w+e0,ν}, c = U_{w+ν,0}, d = U_{w,ν} the mirror plaquette is U_{p'} = a b c* d*, and the
  image of the lower plaquette under θ (time-like links conjugated) is a* d c b*.  Then
      Re tr (a* d c b*) = Re tr (a b c* d*)
  (cyclicity, Re tr X* = Re tr X and (XY)* = Y* X*), at the level of rational complex matrices.
    qMul_congrL/R, qStar_congr, rtr_congr   entrywise congruences (no function extensionality)
    mirror_tr                               the identity above
  Lean 4 core only, no axioms.
-/
import ym.TrCyc

namespace MirrorTr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg TrCyc

theorem qMul_congrL (N : Nat) (X X' Y : CQ) (e : ∀ i j, X i j = X' i j) (i j : Nat) :
    qMul N X Y i j = qMul N X' Y i j := by
  show (sQ N _, sQ N _) = (sQ N _, sQ N _)
  refine pair_eq (sQ_ext N _ _ (fun k => ?_)) (sQ_ext N _ _ (fun k => ?_)) <;> rw [e i k]

theorem qMul_congrR (N : Nat) (X Y Y' : CQ) (e : ∀ i j, Y i j = Y' i j) (i j : Nat) :
    qMul N X Y i j = qMul N X Y' i j := by
  show (sQ N _, sQ N _) = (sQ N _, sQ N _)
  refine pair_eq (sQ_ext N _ _ (fun k => ?_)) (sQ_ext N _ _ (fun k => ?_)) <;> rw [e k j]

theorem qStar_congr (X X' : CQ) (e : ∀ i j, X i j = X' i j) (i j : Nat) : qStar X i j = qStar X' i j := by
  show ((X j i).1, ratR.neg (X j i).2) = ((X' j i).1, ratR.neg (X' j i).2)
  rw [e j i]

theorem rtr_congr (N : Nat) (X Y : CQ) (e : ∀ i j, X i j = Y i j) : rtr N X = rtr N Y :=
  sQ_ext N _ _ (fun i => by show (X i i).1 = (Y i i).1; rw [e i i])

/-- **the reflected time-like plaquette has the Re tr of the mirror plaquette** -/
theorem mirror_tr (N : Nat) (a b c d : CQ) :
    rtr N (qMul N (qMul N (qMul N (qStar a) d) c) (qStar b)) =
      rtr N (qMul N (qMul N (qMul N a b) (qStar c)) (qStar d)) := by
  -- left side to Re tr (d (c (b* a*)))
  have s1 : rtr N (qMul N (qMul N (qMul N (qStar a) d) c) (qStar b)) =
      rtr N (qMul N d (qMul N c (qMul N (qStar b) (qStar a)))) := by
    rw [rtr_comm,
      rtr_congr N _ _ (qMul_congrR N (qStar b) _ _ (qMul_assoc N (qStar a) d c)),
      rtr_congr N _ _ (fun i j => (qMul_assoc N (qStar b) (qStar a) (qMul N d c) i j).symm),
      rtr_comm]
    exact rtr_congr N _ _ (qMul_assoc N d c (qMul N (qStar b) (qStar a)))
  -- right side to the same
  have s2 : rtr N (qMul N (qMul N (qMul N a b) (qStar c)) (qStar d)) =
      rtr N (qMul N d (qMul N c (qMul N (qStar b) (qStar a)))) := by
    rw [← rtr_star]
    refine rtr_congr N _ _ (fun i j => ?_)
    rw [qStar_mul, qMul_congrL N _ d _ (qStar_star d) i j]
    refine qMul_congrR N d _ _ (fun i j => ?_) i j
    rw [qStar_mul, qMul_congrL N _ c _ (qStar_star c) i j]
    exact qMul_congrR N c _ _ (fun i j => qStar_mul N a b i j) i j
  rw [s1, s2]

end MirrorTr

#print axioms MirrorTr.qMul_congrL
#print axioms MirrorTr.qMul_congrR
#print axioms MirrorTr.qStar_congr
#print axioms MirrorTr.rtr_congr
#print axioms MirrorTr.mirror_tr
