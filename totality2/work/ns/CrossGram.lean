/-
  ns/CrossGram.lean — T37 goal NS-CN1c-9c (the Gram matrix of the cross basis): e1 = k × a and e2 = k × e1 are
  orthogonal (e1 · (k × e1) = 0), so the Gram matrix of the two mode fields at k is diagonal and the squared norm
  of c1·e1 + c2·e2 is exactly |e1|² |c1|² + |e2|² |c2|²; no lower-bound estimate is needed.
    dot_cross_self   e · (k × e) = 0
    norm_pair        |c·e + d·f|² = (e·e)|c|² + (f·f)|d|² + 2 (e·f) Re(c conj d)
    norm_orth        e · f = 0  ⇒  |c·e + d·f|² = (e·e)|c|² + (f·f)|d|²
    norm_cross       the cross basis: |c1·e1 + c2·e2|² = |e1|²|c1|² + |e2|²|c2|²
  Lean 4 core plus ns/CrossBasis. Proofs by hand.
-/
import ns.CrossBasis

namespace CrossGram
open LibRat LibRing GalerkinQ CrossBasis

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **e · (k × e) = 0.** -/
theorem dot_cross_self (k e : K3) : dot3 e (crossI k e) = 0 := by
  show e.1 * (k.2.1 * e.2.2 - k.2.2 * e.2.1) + e.2.1 * (k.2.2 * e.1 - k.1 * e.2.2)
      + e.2.2 * (k.1 * e.2.1 - k.2.1 * e.1) = 0
  lib_int

theorem pair_id (e1 e2 e3 f1 f2 f3 cr ci dr di : Q) :
    A (A (A (M (A (M e1 cr) (M f1 dr)) (A (M e1 cr) (M f1 dr))) (M (A (M e1 ci) (M f1 di)) (A (M e1 ci) (M f1 di))))
        (A (M (A (M e2 cr) (M f2 dr)) (A (M e2 cr) (M f2 dr))) (M (A (M e2 ci) (M f2 di)) (A (M e2 ci) (M f2 di)))))
      (A (M (A (M e3 cr) (M f3 dr)) (A (M e3 cr) (M f3 dr))) (M (A (M e3 ci) (M f3 di)) (A (M e3 ci) (M f3 di))))
    = A (A (M (A (A (M e1 e1) (M e2 e2)) (M e3 e3)) (A (M cr cr) (M ci ci)))
        (M (A (A (M f1 f1) (M f2 f2)) (M f3 f3)) (A (M dr dr) (M di di))))
      (M (A (A (A (M e1 f1) (M e2 f2)) (M e3 f3)) (A (A (M e1 f1) (M e2 f2)) (M e3 f3)))
        (A (M cr dr) (M ci di))) := by
  lib_ring

/-- **|c·e + d·f|² with the cross term.** -/
theorem norm_pair (e f : K3) (c d : Cx) :
    vnorm2 (vadd (kvec e c) (kvec f d))
      = A (A (M (qI (dot3 e e)) (cnorm2 c)) (M (qI (dot3 f f)) (cnorm2 d)))
        (M (A (qI (dot3 e f)) (qI (dot3 e f))) (A (M c.re d.re) (M c.im d.im))) := by
  rw [← dot_q e e, ← dot_q f f, ← dot_q e f]
  show A (A (A (M (A (M (qI e.1) c.re) (M (qI f.1) d.re)) (A (M (qI e.1) c.re) (M (qI f.1) d.re)))
        (M (A (M (qI e.1) c.im) (M (qI f.1) d.im)) (A (M (qI e.1) c.im) (M (qI f.1) d.im))))
      (A (M (A (M (qI e.2.1) c.re) (M (qI f.2.1) d.re)) (A (M (qI e.2.1) c.re) (M (qI f.2.1) d.re)))
        (M (A (M (qI e.2.1) c.im) (M (qI f.2.1) d.im)) (A (M (qI e.2.1) c.im) (M (qI f.2.1) d.im)))))
    (A (M (A (M (qI e.2.2) c.re) (M (qI f.2.2) d.re)) (A (M (qI e.2.2) c.re) (M (qI f.2.2) d.re)))
      (M (A (M (qI e.2.2) c.im) (M (qI f.2.2) d.im)) (A (M (qI e.2.2) c.im) (M (qI f.2.2) d.im))))
    = _
  exact pair_id _ _ _ _ _ _ _ _ _ _

/-- **Orthogonal vectors: no cross term.** -/
theorem norm_orth (e f : K3) (c d : Cx) (h : dot3 e f = 0) :
    vnorm2 (vadd (kvec e c) (kvec f d))
      = A (M (qI (dot3 e e)) (cnorm2 c)) (M (qI (dot3 f f)) (cnorm2 d)) := by
  have z0 : qI 0 = ratR.zero := rfl
  rw [norm_pair, h, z0]
  generalize A (M (qI (dot3 e e)) (cnorm2 c)) (M (qI (dot3 f f)) (cnorm2 d)) = X
  generalize A (M c.re d.re) (M c.im d.im) = Y
  lib_ring

/-- **The cross basis at k: the Gram matrix is diagonal.** -/
theorem norm_cross (k a : K3) (c1 c2 : Cx) :
    vnorm2 (vadd (kvec (crossI k a) c1) (kvec (crossI k (crossI k a)) c2))
      = A (M (qI (dot3 (crossI k a) (crossI k a))) (cnorm2 c1))
        (M (qI (dot3 (crossI k (crossI k a)) (crossI k (crossI k a)))) (cnorm2 c2)) :=
  norm_orth _ _ c1 c2 (dot_cross_self k (crossI k a))

end CrossGram

#print axioms CrossGram.dot_cross_self
#print axioms CrossGram.pair_id
#print axioms CrossGram.norm_pair
#print axioms CrossGram.norm_orth
#print axioms CrossGram.norm_cross
