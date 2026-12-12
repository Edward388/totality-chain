/-
  lib/ResShift.lean — T46 shared library: translation invariance of the resultant over a split first argument,
  Res(f(x + t), g(x + t)) = Res(f, g) for f = Π_i (x − a_i)  (any commutative ring).
  f(x + t) = Π_i (x − (a_i − t)); g(x + t) is given by any list g_t of the same length with g_t(x) = g(x + t).
    subL, len_subL      the shifted roots a_i − t
    prodF_shift         Π_i g_t(a_i − t) = Π_i g(a_i)
    res_shift           the invariance (lib/ResSwap.res_split_first on both sides)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResSwap

namespace LibResShift
open DetChain LibRing LibDet LibPoly LibSylvRes LibResSwap LibResPoisson LibResRoots

variable {R : Type} (K : CRing R)

def subL (t : R) : List R → List R
  | [] => []
  | a :: l => K.add a (K.neg t) :: subL t l

theorem len_subL (t : R) : ∀ l : List R, (subL K t l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_subL t l)

theorem prodF_shift (g gt : List R) (t : R) (hev : ∀ x, ev K gt x = ev K g (K.add x t)) :
    ∀ l : List R, prodF K gt (subL K t l) = prodF K g l
  | [] => rfl
  | b :: l => by
    show K.mul (ev K gt (K.add b (K.neg t))) (prodF K gt (subL K t l)) = K.mul (ev K g b) (prodF K g l)
    rw [hev, prodF_shift g gt t hev l, show K.add (K.add b (K.neg t)) t = b by lib_ring]

/-- **Res(f(x + t), g(x + t)) = Res(f, g)** for f = Π(x − a_i), deg g = n. -/
theorem res_shift (n : Nat) (g gt : List R) (hg : g.length = n + 1) (hgt : gt.length = n + 1) (t : R)
    (hev : ∀ x, ev K gt x = ev K g (K.add x t)) (a : R) (as : List R) :
    det K (n + (as.length + 1)) (sylv K n (prodLin K (subL K t (a :: as))) gt)
      = det K (n + (as.length + 1)) (sylv K n (prodLin K (a :: as)) g) := by
  have e := res_split_first K n gt hgt (K.add a (K.neg t)) (subL K t as)
  rw [len_subL] at e
  show det K (n + (as.length + 1)) (sylv K n (prodLin K (K.add a (K.neg t) :: subL K t as)) gt) = _
  rw [e, res_split_first K n g hg a as]
  exact congrArg (K.mul _) (prodF_shift K g gt t hev (a :: as))

end LibResShift

#print axioms LibResShift.len_subL
#print axioms LibResShift.prodF_shift
#print axioms LibResShift.res_shift
