/-
  ns/TriCS.lean — T37 (goal G859c2-s3k, piece d2): Cauchy–Schwarz for the trilinear term of the explicit step, without
  square roots, over an ordered ring.
    cs_ptw   f_i² ≤ p_i·q_i (p, q ≥ 0) for each i  ⇒  (Σf)² ≤ (Σp)(Σq)      (induction; the cross term
             2F·f ≤ P·q + p·Q from (Ff)² ≤ (Pq)(pQ) by YoungMixed.amgm_sq)
    tri_cs   (Σ_r w_r (a'_r·N_r))² ≤ (Σ_r w_r²|a'_r|²)·(Σ_r |N_r|²)         (ForceBound.dot3_cs in each mode)
  i.e. T² ≤ A'·Y with Y = Σ|N|², the first hypothesis of YoungMixed.mixed_young.
  Lean 4 core plus ns/YoungMixed, ns/ForceBound.
-/
import ns.YoungMixed
import ns.ForceBound

namespace TriCS
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AsumCubic FourierGalerkin ForceBound

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem cs_ptw (f p q : I → R) (hp : ∀ i, O.nn (p i)) (hq : ∀ i, O.nn (q i))
    (h : ∀ i, Le K O.toCone (K.mul (f i) (f i)) (K.mul (p i) (q i))) :
    ∀ l : List I, Le K O.toCone (K.mul (lsum K f l) (lsum K f l)) (K.mul (lsum K p l) (lsum K q l))
  | [] => ⟨K.zero, O.nn_zero, by show K.add (K.mul K.zero K.zero) K.zero = K.mul K.zero K.zero; lib_ring⟩
  | x :: l => by
    have ih := cs_ptw f p q hp hq h l
    have hP : O.nn (lsum K p l) := lsum_nn K O.toCone p hp l
    have hQ : O.nn (lsum K q l) := lsum_nn K O.toCone q hq l
    have m1 := le_mul_nn K O.toCone (K.mul (f x) (f x)) _ _ (O.nn_sq (f x)) ih
    have m2 := le_mul_nn K O.toCone (K.mul (lsum K p l) (lsum K q l)) _ _ (O.nn_mul _ _ hP hQ) (h x)
    have hc : Le K O.toCone (K.mul (K.mul (lsum K f l) (f x)) (K.mul (lsum K f l) (f x)))
        (K.mul (K.mul (lsum K p l) (q x)) (K.mul (p x) (lsum K q l))) :=
      le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
        (le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
          (le_trans' K O.toCone _ _ _ m2 (le_of_eq3 K O _ _ (by lib_ring)))))
    have cr := YoungMixed.amgm_sq K O (K.mul (lsum K f l) (f x)) (K.mul (lsum K p l) (q x)) (K.mul (p x) (lsum K q l))
      K.one (O.nn_mul _ _ hP (hq x)) (O.nn_mul _ _ (hp x) hQ) hc
    have s := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ (h x) cr) ih
    show Le K O.toCone (K.mul (K.add (f x) (lsum K f l)) (K.add (f x) (lsum K f l)))
      (K.mul (K.add (p x) (lsum K p l)) (K.add (q x) (lsum K q l)))
    exact le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (le_trans' K O.toCone _ _ _ s (le_of_eq3 K O _ _ (by lib_ring)))

/-- **T² ≤ A'·Σ|N|² for T = Σ w (a'·N).** -/
theorem tri_cs (l : List I) (w : I → R) (a' N : I → V3 R) :
    Le K O.toCone (K.mul (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (N r))) l)
        (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (N r))) l))
      (K.mul (lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (a' r) (a' r))) l)
        (lsum K (fun r => dot3 K (N r) (N r)) l)) :=
  cs_ptw K O _ _ _ (fun r => O.nn_mul _ _ (O.nn_sq (w r)) (dot3_nn K O.toCone (a' r)))
    (fun r => dot3_nn K O.toCone (N r))
    (fun r => le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone (K.mul (w r) (w r)) _ _ (O.nn_sq (w r))
        (dot3_cs K O.toCone (a' r) (N r))) (le_of_eq3 K O _ _ (by lib_ring)))) l

end Ring

end TriCS

#print axioms TriCS.cs_ptw
#print axioms TriCS.tri_cs
