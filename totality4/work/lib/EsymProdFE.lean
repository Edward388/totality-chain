/-
  lib/EsymProdFE.lean — T46 shared library: pairing (lib/EsymDual.paired) passes to tensor products, so the
  functional equation holds for the root list of a tensor product (lib/EsymProdL.prodList).
    paired_append  pairing is preserved by appending
    paired_map     scaling both lists by paired scalars keeps them paired
    paired_prod    paired c L L' and paired e M M' give paired (c e) (prodList L M) (prodList L' M')
    prod_fe        the functional equation of the tensor-product list
    paired_rts_prod the Sym^m tensor Sym^n root lists are paired with constant d^{m+n}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymProdTop

namespace LibEsymProdFE
open DetChain LibRing LibNewton LibEsymDual LibEsymProdL LibTlatSymEsym

section
variable {V : Type} (K : CRing V)

theorem paired_append (c : V) : ∀ (A A' B B' : List V),
    paired K c A A' → paired K c B B' → paired K c (A ++ B) (A' ++ B')
  | [], [], _, _, _, hb => hb
  | [], _ :: _, _, _, ha, _ => nomatch ha
  | _ :: _, [], _, _, ha, _ => nomatch ha
  | x :: A, x' :: A', B, B', ha, hb =>
    And.intro ha.1 (paired_append c A A' B B' ha.2 hb)

theorem paired_map (c e : V) (x x' : V) (hx : K.mul x x' = c) : ∀ (M M' : List V),
    paired K e M M' → paired K (K.mul c e) (M.map (K.mul x)) (M'.map (K.mul x'))
  | [], [], _ => trivial
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | y :: M, y' :: M', h =>
    And.intro (by
      show K.mul (K.mul x y) (K.mul x' y') = K.mul c e
      rw [← hx, ← h.1]
      lib_ring) (paired_map c e x x' hx M M' h.2)

/-- **Pairing passes to the tensor product.** -/
theorem paired_prod (c e : V) : ∀ (L L' M M' : List V),
    paired K c L L' → paired K e M M' → paired K (K.mul c e) (prodList K L M) (prodList K L' M')
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, hl, _ => nomatch hl
  | _ :: _, [], _, _, hl, _ => nomatch hl
  | x :: L, x' :: L', M, M', hl, hm =>
    paired_append K (K.mul c e) (M.map (K.mul x)) (M'.map (K.mul x'))
      (prodList K L M) (prodList K L' M')
      (paired_map K c e x x' hl.1 M M' hm) (paired_prod c e L L' M M' hl.2 hm)

/-- **The functional equation of the tensor-product list.** -/
theorem prod_fe (c e : V) (L L' M M' : List V) (hl : paired K c L L') (hm : paired K e M M')
    (k r : Nat) (h : L.length * M.length = k + r) :
    K.mul (esym K (prodList K L' M') k) (LibNewtonLast.pr K (prodList K L M))
      = K.mul (LibTlatUpPow.pw K (K.mul c e) k) (esym K (prodList K L M) r) := by
  have hlen : (prodList K L M).length = k + r := by rw [prod_len K L M]; exact h
  exact esym_dual K (K.mul c e) k r (prodList K L M) (prodList K L' M')
    (paired_prod K c e L L' M M' hl hm) hlen

/-- **The Sym^m tensor Sym^n root lists under the swap of the parameters.** -/
theorem paired_rts_prod (al be : V) (m n : Nat) :
    paired K (K.mul (LibTlatUpPow.pw K (K.mul al be) m) (LibTlatUpPow.pw K (K.mul al be) n))
      (prodList K (rts K al be m 0) (rts K al be n 0))
      (prodList K (rts K be al m 0) (rts K be al n 0)) := by
  have h1 : paired K (LibTlatUpPow.pw K (K.mul al be) m) (rts K al be m 0) (rts K be al m 0) := by
    have h := LibTlatSymFE.paired_rts K al be m 0
    rw [show m + 0 = m from rfl] at h
    exact h
  have h2 : paired K (LibTlatUpPow.pw K (K.mul al be) n) (rts K al be n 0) (rts K be al n 0) := by
    have h := LibTlatSymFE.paired_rts K al be n 0
    rw [show n + 0 = n from rfl] at h
    exact h
  exact paired_prod K _ _ (rts K al be m 0) (rts K be al m 0) (rts K al be n 0) (rts K be al n 0) h1 h2
end

end LibEsymProdFE

#print axioms LibEsymProdFE.paired_append
#print axioms LibEsymProdFE.paired_map
#print axioms LibEsymProdFE.paired_prod
#print axioms LibEsymProdFE.prod_fe
#print axioms LibEsymProdFE.paired_rts_prod
