/-
  ns/CrossBasis.lean — T37 goal NS-CN1c-9a (coordinates on the real divergence-free subspace, the basis):
  for a wave vector k and an auxiliary integer vector a, the integer vectors e1 = k × a and e2 = k × (k × a) are
  orthogonal to k, so the mode fields c·e1, c·e2 at k are divergence free; placing c at k and conj c at −k gives
  a real divergence-free pair. No normalization: everything stays over Z and Q.
    qI_add, qI_mul, qI_neg    the integers sit in Q as a ring
    crossI, dot3              the integer cross and dot products
    dot_cross                 k · (k × a) = 0
    dot_kneg                  (−k) · e = −(k · e)
    kdot_kvec                 kdot k (c·e) = (k · e) c
    div_kvec                  k · e = 0  ⇒  kdot k (c·e) = 0
    div_e1, div_e2            the two basis fields are divergence free at k
    div_e1_neg, div_e2_neg    and at −k
    conj_kvec                 conj (c·e) = (conj c)·e   (the −k entry of a real pair)
  Lean 4 core plus ns/FlatV. Proofs by hand.
-/
import ns.FlatV

namespace CrossBasis
open LibRat LibRing GalerkinQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem qI_add (a b : Int) : addQ (qI a) (qI b) = qI (a + b) := by
  unfold qI
  rw [add_nn]
  apply (normQ_eq_iff _ _ _ _ _ _).2
  show (a * 1 + b * 1) * 1 = (a + b) * (1 * 1)
  lib_int

theorem qI_mul (a b : Int) : mulQ (qI a) (qI b) = qI (a * b) := by
  unfold qI
  rw [mul_nn]

theorem qI_neg (a : Int) : negQ (qI a) = qI (-a) := by
  unfold qI
  exact neg_n a 1 _

/-- The integer cross product. -/
def crossI (k a : K3) : K3 :=
  (k.2.1 * a.2.2 - k.2.2 * a.2.1, k.2.2 * a.1 - k.1 * a.2.2, k.1 * a.2.1 - k.2.1 * a.1)

/-- The integer dot product. -/
def dot3 (k e : K3) : Int := k.1 * e.1 + k.2.1 * e.2.1 + k.2.2 * e.2.2

/-- **k · (k × a) = 0.** -/
theorem dot_cross (k a : K3) : dot3 k (crossI k a) = 0 := by
  show k.1 * (k.2.1 * a.2.2 - k.2.2 * a.2.1) + k.2.1 * (k.2.2 * a.1 - k.1 * a.2.2)
      + k.2.2 * (k.1 * a.2.1 - k.2.1 * a.1) = 0
  lib_int

theorem dot_kneg (k e : K3) : dot3 (kneg k) e = -(dot3 k e) := by
  show (-k.1) * e.1 + (-k.2.1) * e.2.1 + (-k.2.2) * e.2.2 = -(k.1 * e.1 + k.2.1 * e.2.1 + k.2.2 * e.2.2)
  lib_int

theorem comp_id (k1 k2 k3 e1 e2 e3 x : Q) :
    A (A (M k1 (M e1 x)) (M k2 (M e2 x))) (M k3 (M e3 x))
      = M (A (A (M k1 e1) (M k2 e2)) (M k3 e3)) x := by
  lib_ring

theorem dot_q (k e : K3) :
    A (A (M (qI k.1) (qI e.1)) (M (qI k.2.1) (qI e.2.1))) (M (qI k.2.2) (qI e.2.2)) = qI (dot3 k e) := by
  show addQ (addQ (mulQ (qI k.1) (qI e.1)) (mulQ (qI k.2.1) (qI e.2.1))) (mulQ (qI k.2.2) (qI e.2.2)) = qI (dot3 k e)
  rw [qI_mul k.1 e.1, qI_mul k.2.1 e.2.1, qI_mul k.2.2 e.2.2]
  exact (congrArg (fun t => addQ t (qI (k.2.2 * e.2.2))) (qI_add _ _)).trans (qI_add _ _)

/-- **kdot k (c·e) = (k · e) c.** -/
theorem kdot_kvec (k e : K3) (c : Cx) : kdot k (kvec e c) = csc (qI (dot3 k e)) c := by
  have hr : A (A (M (qI k.1) (M (qI e.1) c.re)) (M (qI k.2.1) (M (qI e.2.1) c.re))) (M (qI k.2.2) (M (qI e.2.2) c.re))
      = M (qI (dot3 k e)) c.re := by
    rw [comp_id, dot_q]
  have hi : A (A (M (qI k.1) (M (qI e.1) c.im)) (M (qI k.2.1) (M (qI e.2.1) c.im))) (M (qI k.2.2) (M (qI e.2.2) c.im))
      = M (qI (dot3 k e)) c.im := by
    rw [comp_id, dot_q]
  show (⟨A (A (M (qI k.1) (M (qI e.1) c.re)) (M (qI k.2.1) (M (qI e.2.1) c.re))) (M (qI k.2.2) (M (qI e.2.2) c.re)),
      A (A (M (qI k.1) (M (qI e.1) c.im)) (M (qI k.2.1) (M (qI e.2.1) c.im))) (M (qI k.2.2) (M (qI e.2.2) c.im))⟩ : Cx)
    = ⟨M (qI (dot3 k e)) c.re, M (qI (dot3 k e)) c.im⟩
  rw [hr, hi]

/-- **A mode field along a vector orthogonal to k is divergence free.** -/
theorem div_kvec (k e : K3) (c : Cx) (h : dot3 k e = 0) : kdot k (kvec e c) = cz := by
  rw [kdot_kvec, h]
  show (⟨M ratR.zero c.re, M ratR.zero c.im⟩ : Cx) = ⟨ratR.zero, ratR.zero⟩
  rw [DetChain.zero_mul', DetChain.zero_mul']

theorem div_e1 (k a : K3) (c : Cx) : kdot k (kvec (crossI k a) c) = cz :=
  div_kvec k _ c (dot_cross k a)

theorem div_e2 (k a : K3) (c : Cx) : kdot k (kvec (crossI k (crossI k a)) c) = cz :=
  div_kvec k _ c (dot_cross k (crossI k a))

theorem div_neg (k e : K3) (c : Cx) (h : dot3 k e = 0) : kdot (kneg k) (kvec e c) = cz := by
  apply div_kvec
  rw [dot_kneg, h]
  all_goals rfl

theorem div_e1_neg (k a : K3) (c : Cx) : kdot (kneg k) (kvec (crossI k a) c) = cz :=
  div_neg k _ c (dot_cross k a)

theorem div_e2_neg (k a : K3) (c : Cx) : kdot (kneg k) (kvec (crossI k (crossI k a)) c) = cz :=
  div_neg k _ c (dot_cross k (crossI k a))

theorem conj_c (q : Q) (c : Cx) : conj (csc q c) = csc q (conj c) := by
  show (⟨M q c.re, N (M q c.im)⟩ : Cx) = ⟨M q c.re, M q (N c.im)⟩
  have e : N (M q c.im) = M q (N c.im) := by lib_ring
  rw [e]

/-- **The −k entry of a real pair: conj (c·e) = (conj c)·e.** -/
theorem conj_kvec (e : K3) (c : Cx) : vconj (kvec e c) = kvec e (conj c) := by
  show (⟨conj (csc (qI e.1) c), conj (csc (qI e.2.1) c), conj (csc (qI e.2.2) c)⟩ : V)
    = ⟨csc (qI e.1) (conj c), csc (qI e.2.1) (conj c), csc (qI e.2.2) (conj c)⟩
  rw [conj_c, conj_c, conj_c]

end CrossBasis

#print axioms CrossBasis.qI_add
#print axioms CrossBasis.qI_mul
#print axioms CrossBasis.qI_neg
#print axioms CrossBasis.crossI
#print axioms CrossBasis.dot3
#print axioms CrossBasis.dot_cross
#print axioms CrossBasis.dot_kneg
#print axioms CrossBasis.comp_id
#print axioms CrossBasis.dot_q
#print axioms CrossBasis.kdot_kvec
#print axioms CrossBasis.div_kvec
#print axioms CrossBasis.div_e1
#print axioms CrossBasis.div_e2
#print axioms CrossBasis.div_neg
#print axioms CrossBasis.div_e1_neg
#print axioms CrossBasis.div_e2_neg
#print axioms CrossBasis.conj_c
#print axioms CrossBasis.conj_kvec
