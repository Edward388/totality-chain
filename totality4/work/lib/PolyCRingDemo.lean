/-
  lib/PolyCRingDemo.lean — T46 shared library: lib_ring at work in the polynomial ring of lib/PolyCRing.
  The Pell identity for Chebyshev polynomials is re-derived inside R[x] from the two linear relations
  T_(k+1) = U_(k+1) - x U_k and U_(k+2) = 2x U_(k+1) - U_k by ring arithmetic alone, then read back as an
  identity of coefficient lists (compare lib/ChebPellCf, which needed hand coefficient bookkeeping):
    emb_cons0      emb (0 :: a) = x · emb a
    rel_T, rel_U   the two linear relations in R[x]
    pell_ring      T_(n+1)^2 - (x^2 - 1) U_n^2 = 1 in R[x]
    pell_list      the same as coefficient lists
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyEv
import lib.ChebPellCf

namespace LibPolyCRingDemo
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv
  LibChebPoly LibChebU

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem emb_cons0 (a : List R) : emb K (K.zero :: a) = (polyR K).mul (Xp K) (emb K a) := by
  rw [emb_ext K (K.zero :: a) (mulP K [K.zero, K.one] a) (fun j => (LibChebPellCf.cf_x_cons K a j).symm), emb_mul]; rfl

theorem emb_two : emb K [two K] = (polyR K).add (polyR K).one (polyR K).one := by
  rw [show [two K] = addP K [K.one] [K.one] from rfl, emb_add]; rfl

theorem rel_T (k : Nat) :
    emb K (chT K (k + 1)) = (polyR K).add (emb K (chU K (k + 1))) ((polyR K).neg ((polyR K).mul (Xp K) (emb K (chU K k)))) := by
  rw [emb_ext K _ _ (T_eq_U K k)]
  show emb K (addP K (chU K (k + 1)) (mulC K (K.neg K.one) (K.zero :: chU K k))) = _
  rw [emb_add, emb_neg, emb_cons0]

theorem rel_U (k : Nat) :
    emb K (chU K (k + 2)) = (polyR K).add ((polyR K).mul (Xp K) ((polyR K).mul ((polyR K).add (polyR K).one (polyR K).one)
      (emb K (chU K (k + 1))))) ((polyR K).neg (emb K (chU K k))) := by
  show emb K (addP K (K.zero :: mulC K (two K) (chU K (k + 1))) (mulC K (K.neg K.one) (chU K k))) = _
  rw [emb_add, emb_neg, emb_cons0, emb_mulC, emb_two]

/-- **Pell identity inside R[x], by lib_ring.** -/
theorem pell_ring : ∀ n : Nat,
    (polyR K).add ((polyR K).mul (emb K (chT K (n + 1))) (emb K (chT K (n + 1))))
      ((polyR K).neg ((polyR K).mul ((polyR K).add ((polyR K).mul (Xp K) (Xp K)) ((polyR K).neg (polyR K).one))
        ((polyR K).mul (emb K (chU K n)) (emb K (chU K n))))) = (polyR K).one
  | 0 => by
    show (polyR K).add ((polyR K).mul (Xp K) (Xp K))
      ((polyR K).neg ((polyR K).mul ((polyR K).add ((polyR K).mul (Xp K) (Xp K)) ((polyR K).neg (polyR K).one))
        ((polyR K).mul (polyR K).one (polyR K).one))) = (polyR K).one
    lib_ring
  | n + 1 => by
    have ih := pell_ring n
    rw [rel_T K n] at ih
    rw [rel_T K (n + 1), rel_U K n]
    refine Eq.trans ?_ ih
    lib_ring

/-- **The same identity as coefficient lists.** -/
theorem pell_list (n : Nat) :
    CEq K (addP K (mulP K (chT K (n + 1)) (chT K (n + 1)))
      (mulC K (K.neg K.one) (mulP K [K.neg K.one, K.zero, K.one] (mulP K (chU K n) (chU K n))))) [K.one] := by
  refine (emb_eq_iff K _ _).1 ?_
  have hW : emb K [K.neg K.one, K.zero, K.one]
      = (polyR K).add ((polyR K).mul (Xp K) (Xp K)) ((polyR K).neg (polyR K).one) := by
    rw [show [K.neg K.one, K.zero, K.one] = addP K (mulC K (K.neg K.one) [K.one]) (K.zero :: K.zero :: [K.one]) from
        congrArg (fun c => [c, K.zero, K.one]) (by show K.neg K.one = K.add (K.mul (K.neg K.one) K.one) K.zero; lib_ring),
      emb_add, emb_neg, emb_cons0, emb_cons0]
    show _ = (polyR K).add ((polyR K).mul (Xp K) (Xp K)) ((polyR K).neg (polyR K).one)
    rw [show emb K [K.one] = (polyR K).one from rfl]
    lib_ring
  rw [emb_add, emb_neg, emb_mul, emb_mul, emb_mul, hW, pell_ring K n]; rfl

end LibPolyCRingDemo

#print axioms LibPolyCRingDemo.emb_cons0
#print axioms LibPolyCRingDemo.emb_two
#print axioms LibPolyCRingDemo.rel_T
#print axioms LibPolyCRingDemo.rel_U
#print axioms LibPolyCRingDemo.pell_ring
#print axioms LibPolyCRingDemo.pell_list
