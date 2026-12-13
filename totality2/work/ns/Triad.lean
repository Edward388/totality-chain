/-
  ns/Triad.lean — T37 goal NS-CN1c-8c1 (iii) (energy orthogonality, the triad cancellation): for integer vectors
  p + q + r = 0 and a divergence-free mode p · a = 0, the two triad terms obtained by exchanging q and r cancel:
    tri q a b c + tri r a c b = 0,   tri q a b c = Re[i (q · a) (b · c)]   (b · c the complex bilinear product).
  This is the pointwise step of the sum over k of Re<nonlin R s k, s_k> = 0 (reindex r = -k, real field
  s(-k) = conj s(k)).
    qI_add, qI_neg    the integer embedding qI is additive
    tri_sum           tri q a b c + tri r a c b = -tri p a b c   when q = -p - r (componentwise)
    tri_zero          kdot p a = 0 gives tri p a b c = 0
    triad_pair        the statement
  Lean 4 core plus ns/GalerkinQ. Proofs by hand.
-/
import ns.GalerkinQ

namespace Triad
open LibRat LibRing LibInt GalerkinQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem qI_add (x y : Int) : qI (x + y) = addQ (qI x) (qI y) := by
  show normQ (x + y) 1 _ = addQ (normQ x 1 _) (normQ y 1 _)
  rw [add_nn x y 1 1]
  apply (normQ_eq_iff _ _ _ _ _ _).2
  show (x + y) * 1 = (x * 1 + y * 1) * 1
  lib_int

theorem qI_neg (x : Int) : qI (-x) = negQ (qI x) := (neg_n x 1 _).symm

/-- The complex bilinear product b . c (no conjugation). -/
def bil (b c : V) : Cx := cadd (cadd (cmul b.x c.x) (cmul b.y c.y)) (cmul b.z c.z)

/-- Re[i (q . a) (b . c)]. -/
def tri (q : K3) (a b c : V) : Q := (cmul (cI (kdot q a)) (bil b c)).re

/-- The identity on coordinates. -/
theorem tri_id (a b c : V) (p r : K3) :
    (A (A (M (N (A (A (M (A (N (qI p.1)) (N (qI r.1))) a.x.im) (M (A (N (qI p.2.1)) (N (qI r.2.1))) a.y.im)) (M (A (N (qI p.2.2)) (N (qI r.2.2))) a.z.im))) (A (A (A (M b.x.re c.x.re) (N (M b.x.im c.x.im))) (A (M b.y.re c.y.re) (N (M b.y.im c.y.im)))) (A (M b.z.re c.z.re) (N (M b.z.im c.z.im))))) (N (M (A (A (M (A (N (qI p.1)) (N (qI r.1))) a.x.re) (M (A (N (qI p.2.1)) (N (qI r.2.1))) a.y.re)) (M (A (N (qI p.2.2)) (N (qI r.2.2))) a.z.re)) (A (A (A (M b.x.re c.x.im) (M b.x.im c.x.re)) (A (M b.y.re c.y.im) (M b.y.im c.y.re))) (A (M b.z.re c.z.im) (M b.z.im c.z.re)))))) (A (M (N (A (A (M (qI r.1) a.x.im) (M (qI r.2.1) a.y.im)) (M (qI r.2.2) a.z.im))) (A (A (A (M c.x.re b.x.re) (N (M c.x.im b.x.im))) (A (M c.y.re b.y.re) (N (M c.y.im b.y.im)))) (A (M c.z.re b.z.re) (N (M c.z.im b.z.im))))) (N (M (A (A (M (qI r.1) a.x.re) (M (qI r.2.1) a.y.re)) (M (qI r.2.2) a.z.re)) (A (A (A (M c.x.re b.x.im) (M c.x.im b.x.re)) (A (M c.y.re b.y.im) (M c.y.im b.y.re))) (A (M c.z.re b.z.im) (M c.z.im b.z.re)))))))
      = (N (A (M (N (A (A (M (qI p.1) a.x.im) (M (qI p.2.1) a.y.im)) (M (qI p.2.2) a.z.im))) (A (A (A (M b.x.re c.x.re) (N (M b.x.im c.x.im))) (A (M b.y.re c.y.re) (N (M b.y.im c.y.im)))) (A (M b.z.re c.z.re) (N (M b.z.im c.z.im))))) (N (M (A (A (M (qI p.1) a.x.re) (M (qI p.2.1) a.y.re)) (M (qI p.2.2) a.z.re)) (A (A (A (M b.x.re c.x.im) (M b.x.im c.x.re)) (A (M b.y.re c.y.im) (M b.y.im c.y.re))) (A (M b.z.re c.z.im) (M b.z.im c.z.re))))))) := by
  lib_ring

theorem qI_split (x z : Int) : qI (-x - z) = A (N (qI x)) (N (qI z)) := by
  have e : -x - z = -x + -z := rfl
  rw [e, qI_add, qI_neg, qI_neg]
  rfl

theorem tri_sum (a b c : V) (p q r : K3) (h1 : q.1 = -p.1 - r.1) (h2 : q.2.1 = -p.2.1 - r.2.1)
    (h3 : q.2.2 = -p.2.2 - r.2.2) : A (tri q a b c) (tri r a c b) = N (tri p a b c) := by
  have e1 : qI q.1 = A (N (qI p.1)) (N (qI r.1)) := by rw [h1]; exact qI_split _ _
  have e2 : qI q.2.1 = A (N (qI p.2.1)) (N (qI r.2.1)) := by rw [h2]; exact qI_split _ _
  have e3 : qI q.2.2 = A (N (qI p.2.2)) (N (qI r.2.2)) := by rw [h3]; exact qI_split _ _
  show (A (A (M (N (A (A (M (qI q.1) a.x.im) (M (qI q.2.1) a.y.im)) (M (qI q.2.2) a.z.im))) (A (A (A (M b.x.re c.x.re) (N (M b.x.im c.x.im))) (A (M b.y.re c.y.re) (N (M b.y.im c.y.im)))) (A (M b.z.re c.z.re) (N (M b.z.im c.z.im))))) (N (M (A (A (M (qI q.1) a.x.re) (M (qI q.2.1) a.y.re)) (M (qI q.2.2) a.z.re)) (A (A (A (M b.x.re c.x.im) (M b.x.im c.x.re)) (A (M b.y.re c.y.im) (M b.y.im c.y.re))) (A (M b.z.re c.z.im) (M b.z.im c.z.re)))))) (A (M (N (A (A (M (qI r.1) a.x.im) (M (qI r.2.1) a.y.im)) (M (qI r.2.2) a.z.im))) (A (A (A (M c.x.re b.x.re) (N (M c.x.im b.x.im))) (A (M c.y.re b.y.re) (N (M c.y.im b.y.im)))) (A (M c.z.re b.z.re) (N (M c.z.im b.z.im))))) (N (M (A (A (M (qI r.1) a.x.re) (M (qI r.2.1) a.y.re)) (M (qI r.2.2) a.z.re)) (A (A (A (M c.x.re b.x.im) (M c.x.im b.x.re)) (A (M c.y.re b.y.im) (M c.y.im b.y.re))) (A (M c.z.re b.z.im) (M c.z.im b.z.re)))))))
    = (N (A (M (N (A (A (M (qI p.1) a.x.im) (M (qI p.2.1) a.y.im)) (M (qI p.2.2) a.z.im))) (A (A (A (M b.x.re c.x.re) (N (M b.x.im c.x.im))) (A (M b.y.re c.y.re) (N (M b.y.im c.y.im)))) (A (M b.z.re c.z.re) (N (M b.z.im c.z.im))))) (N (M (A (A (M (qI p.1) a.x.re) (M (qI p.2.1) a.y.re)) (M (qI p.2.2) a.z.re)) (A (A (A (M b.x.re c.x.im) (M b.x.im c.x.re)) (A (M b.y.re c.y.im) (M b.y.im c.y.re))) (A (M b.z.re c.z.im) (M b.z.im c.z.re)))))))
  rw [e1, e2, e3]
  exact tri_id a b c p r

theorem tri_zero (p : K3) (a b c : V) (hp : kdot p a = cz) : tri p a b c = ratR.zero := by
  unfold tri
  rw [hp]
  show A (M (N ratR.zero) (bil b c).re) (N (M ratR.zero (bil b c).im)) = ratR.zero
  generalize (bil b c).re = u
  generalize (bil b c).im = v
  lib_ring

/-- **Triad cancellation.** -/
theorem triad_pair (a b c : V) (p q r : K3) (hp : kdot p a = cz) (h1 : q.1 = -p.1 - r.1)
    (h2 : q.2.1 = -p.2.1 - r.2.1) (h3 : q.2.2 = -p.2.2 - r.2.2) :
    A (tri q a b c) (tri r a c b) = ratR.zero := by
  rw [tri_sum a b c p q r h1 h2 h3, tri_zero p a b c hp]
  lib_ring

end Triad

#print axioms Triad.qI_add
#print axioms Triad.qI_neg
#print axioms Triad.bil
#print axioms Triad.tri
#print axioms Triad.tri_id
#print axioms Triad.qI_split
#print axioms Triad.tri_sum
#print axioms Triad.tri_zero
#print axioms Triad.triad_pair
