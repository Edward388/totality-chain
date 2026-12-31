/-
  ns/B4Par.lean — T37 goal G795cnR3-L-7d-2d-1 (the midpoint sum condition from the two end states): for nonnegative
  weights W, the weighted size of the midpoint sum s = a' + a is at most twice the sum of the two weighted sizes,
      sum_p W_p |a'_p + a_p|^2 <= 2 sum_p W_p |a'_p|^2 + 2 sum_p W_p |a_p|^2    (b4_par)
  so the absorption condition c4 iota^2 B4(s) <= nu^2 of ns/H4MonoCN follows from 2 c4 iota^2 (B4(a') + B4(a)) <= nu^2.
    wle      Le x y and 0 <= w give Le (w x) (w y)
    b4_par   the statement
  Lean 4 core plus ns/CNYoung, ns/CNResid3, ns/ForceLip. Proofs by hand.
-/
import ns.CNYoung
import ns.CNResid3
import ns.ForceLip
import ns.DyadicSmallGlobal

namespace B4Par
open DetChain NSChain DyadicSmallGlobal LibRing FourierGalerkin GalerkinForce

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

/-- Multiplying an inequality by a nonnegative weight. -/
theorem wle (w x y : R) (hw : O.nn w) (h : Le K O.toCone x y) : Le K O.toCone (K.mul w x) (K.mul w y) :=
  match h with
  | ⟨d, hd, e⟩ => ⟨K.mul w d, O.nn_mul _ _ hw hd, by rw [← e]; lib_ring⟩

/-- **The weighted size of a' + a is at most twice the sum of the weighted sizes of a' and a.** -/
theorem b4_par (l : List I) (W : I → R) (hW : ∀ p, O.nn (W p)) (a a' : I → V3 R) :
    Le K O.toCone (lsum K (fun p => K.mul (W p) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l)
      (K.add (K.mul (K.add K.one K.one) (lsum K (fun p => K.mul (W p) (dot3 K (a' p) (a' p))) l))
        (K.mul (K.add K.one K.one) (lsum K (fun p => K.mul (W p) (dot3 K (a p) (a p))) l))) := by
  have pt : ∀ p, Le K O.toCone (K.mul (W p) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p))))
      (K.add (K.mul (K.add K.one K.one) (K.mul (W p) (dot3 K (a' p) (a' p))))
        (K.mul (K.add K.one K.one) (K.mul (W p) (dot3 K (a p) (a p))))) := by
    intro p
    have h := wle K O (W p) _ _ (hW p) (ForceLip.sq_add_le K O.toCone (a' p) (a p))
    have e : K.mul (W p) (K.add (K.mul (K.add K.one K.one) (dot3 K (a' p) (a' p))) (K.mul (K.add K.one K.one) (dot3 K (a p) (a p))))
        = K.add (K.mul (K.add K.one K.one) (K.mul (W p) (dot3 K (a' p) (a' p))))
          (K.mul (K.add K.one K.one) (K.mul (W p) (dot3 K (a p) (a p)))) := by
      generalize W p = w
      generalize dot3 K (a' p) (a' p) = x
      generalize dot3 K (a p) (a p) = y
      lib_ring
    rw [e] at h
    exact h
  have s := CNYoung.lsum_le2 K O.toCone _ _ pt l
  rw [CNResid3.lsum_add2 K, CNResid3.lsum_scale K, CNResid3.lsum_scale K] at s
  exact s

end Gen
end B4Par

#print axioms B4Par.wle
#print axioms B4Par.b4_par
