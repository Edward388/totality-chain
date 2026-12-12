/-
  lib/ResDerSplit.lean — T46 shared library: the resultant of a split monic polynomial and its derivative
  (any commutative ring).
    len_prodLin2    |Π_(a :: as) (x − ·)| = |as| + 2
    res_der_split   Res(f, f') = Π_i f'(a_i)  for f = Π_i (x − a_i), at least one root (sign (−1)^(m(m−1)) = 1)
    res_der_split_ne   no zero divisors, 1 ≠ 0, all f'(a_i) ≠ 0 ⇒ Res(f, f') ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResSwap
import lib.PolyDer

namespace LibResDerSplit
open DetChain LibRing LibDet LibPoly LibSylvRes LibResRoots LibResPoisson LibResSwap LibPolyDer

variable {R : Type} (K : CRing R)

theorem len_prodLin2 (a : R) (as : List R) : (prodLin K (a :: as)).length = as.length + 2 :=
  len_prodLin K (a :: as)

/-- **Res(f, f') = Π_i f'(a_i) for f = Π_i (x − a_i).** -/
theorem res_der_split (a : R) (as : List R) :
    det K (as.length + (as.length + 1)) (sylv K as.length (prodLin K (a :: as)) (der K (prodLin K (a :: as))))
      = prodF K (der K (prodLin K (a :: as))) (a :: as) := by
  rw [res_split_first K as.length _ (len_der K as.length _ (len_prodLin2 K a as)) a as,
    show (as.length + 1) * as.length = as.length * (as.length + 1) by lib_nat, sg_mul_succ]
  lib_ring

theorem prodF_ne (hK : NoZD K) (h10 : ¬ K.one = K.zero) (g : List R) : ∀ bs : List R,
    (∀ b, b ∈ bs → ¬ ev K g b = K.zero) → ¬ prodF K g bs = K.zero
  | [], _ => h10
  | b :: bs, h => fun e => by
    cases hK _ _ e with
    | inl h1 => exact h b (List.Mem.head _) h1
    | inr h2 => exact prodF_ne hK h10 g bs (fun c hc => h c (List.Mem.tail _ hc)) h2

/-- **Simple roots give Res(f, f') ≠ 0.** -/
theorem res_der_split_ne (hK : NoZD K) (h10 : ¬ K.one = K.zero) (a : R) (as : List R)
    (h : ∀ b, b ∈ a :: as → ¬ ev K (der K (prodLin K (a :: as))) b = K.zero) :
    ¬ det K (as.length + (as.length + 1)) (sylv K as.length (prodLin K (a :: as)) (der K (prodLin K (a :: as)))) = K.zero := by
  rw [res_der_split]; exact prodF_ne K hK h10 _ (a :: as) h

end LibResDerSplit

#print axioms LibResDerSplit.len_prodLin2
#print axioms LibResDerSplit.res_der_split
#print axioms LibResDerSplit.prodF_ne
#print axioms LibResDerSplit.res_der_split_ne
