/-
  lib/ResRoots.lean — T46 shared library: resultants and discriminants through the roots (any commutative ring).
    res_lin_lin    Res(x − a, x − b) = b − a
    disc2_roots    disc2 1 (−(r+s)) (rs) = (r − s)²
    disc3_roots    disc3 of (x − r)(x − s)(x − t) = ((r − s)(r − t)(s − t))²
    lgo, lmul, prodLin, len_lgo, ev_lgo, len_prodLin, ev_prodLin   (x − b)·p as a list and Π (x − b_i)
    res_prod       Res(x − a, Π (x − b_i)) = (−1)^n Π (a − b_i)
    prodX_ne, res_prod_ne    no zero divisors, 1 ≠ 0, all a − b_i ≠ 0 ⇒ Res(x − a, Π (x − b_i)) ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResLin
import lib.DiscRes
import lib.PolyFactor

namespace LibResRoots
open DetChain LibRing LibDet LibPoly LibSylvRes LibResLin LibDiscRes

variable {R : Type} (K : CRing R)

/-- **Res(x − a, x − b) = b − a.** -/
theorem res_lin_lin (a b : R) :
    det K (1 + 1) (sylv K 1 [K.neg a, K.one] [K.neg b, K.one]) = K.add b (K.neg a) := by
  rw [res_lin K 1 a [K.neg b, K.one] rfl]
  show K.mul (K.mul K.one (K.neg K.one)) (K.add (K.neg b) (K.mul a (K.add K.one (K.mul a K.zero)))) = _
  lib_ring

/-- **disc of a monic quadratic is the squared root difference.** -/
theorem disc2_roots (r s : R) :
    disc2 K K.one (K.neg (K.add r s)) (K.mul r s) = K.mul (K.add r (K.neg s)) (K.add r (K.neg s)) := by
  unfold disc2; lib_ring

/-- **disc of a monic cubic is the squared product of root differences.** -/
theorem disc3_roots (r s t : R) :
    disc3 K K.one (K.neg (K.add (K.add r s) t)) (K.add (K.add (K.mul r s) (K.mul r t)) (K.mul s t))
      (K.neg (K.mul (K.mul r s) t))
    = K.mul (K.mul (K.mul (K.add r (K.neg s)) (K.add r (K.neg t))) (K.add s (K.neg t)))
        (K.mul (K.mul (K.add r (K.neg s)) (K.add r (K.neg t))) (K.add s (K.neg t))) := by
  unfold disc3; lib_ring

/-- (x − b)·p computed coefficientwise with a carry: go p c = c + (x − b) p. -/
def lgo (b : R) : List R → R → List R
  | [], c => [c]
  | d :: p, c => K.add c (K.neg (K.mul b d)) :: lgo b p d

def lmul (b : R) (p : List R) : List R := lgo K b p K.zero

theorem len_lgo (b : R) : ∀ (p : List R) (c : R), (lgo K b p c).length = p.length + 1
  | [], _ => rfl
  | _ :: p, _ => congrArg Nat.succ (len_lgo b p _)

theorem ev_lgo (b x : R) : ∀ (p : List R) (c : R),
    ev K (lgo K b p c) x = K.add c (K.mul (K.add x (K.neg b)) (ev K p x))
  | [], c => by show K.add c (K.mul x K.zero) = K.add c (K.mul _ K.zero); lib_ring
  | d :: p, c => by
    show K.add (K.add c (K.neg (K.mul b d))) (K.mul x (ev K (lgo K b p d) x)) = K.add c (K.mul _ (K.add d (K.mul x (ev K p x))))
    rw [ev_lgo b x p d]; lib_ring

def prodLin : List R → List R
  | [] => [K.one]
  | b :: bs => lmul K b (prodLin bs)

theorem len_prodLin : ∀ bs : List R, (prodLin K bs).length = bs.length + 1
  | [] => rfl
  | b :: bs => (len_lgo K b (prodLin K bs) K.zero).trans (congrArg Nat.succ (len_prodLin bs))

theorem ev_prodLin (x : R) : ∀ bs : List R, ev K (prodLin K bs) x = LibPolyFactor.prodX K x bs
  | [] => by show K.add K.one (K.mul x K.zero) = K.one; lib_ring
  | b :: bs => by
    show ev K (lgo K b (prodLin K bs) K.zero) x = K.mul (K.add x (K.neg b)) (LibPolyFactor.prodX K x bs)
    rw [ev_lgo, ev_prodLin x bs]; lib_ring

/-- **Res(x − a, Π (x − b_i)) = (−1)^n Π (a − b_i).** -/
theorem res_prod (a : R) (bs : List R) :
    det K (bs.length + 1) (sylv K bs.length [K.neg a, K.one] (prodLin K bs))
      = K.mul (sg K bs.length) (LibPolyFactor.prodX K a bs) := by
  rw [res_lin K bs.length a (prodLin K bs) (len_prodLin K bs), ev_prodLin]

theorem prodX_ne (hK : NoZD K) (h10 : ¬ K.one = K.zero) (a : R) : ∀ bs : List R, (∀ b, b ∈ bs → ¬ K.add a (K.neg b) = K.zero) →
    ¬ LibPolyFactor.prodX K a bs = K.zero
  | [], _ => h10
  | b :: bs, h => fun e => by
    cases hK _ _ e with
    | inl h1 => exact h b (List.Mem.head _) h1
    | inr h2 => exact prodX_ne hK h10 a bs (fun c hc => h c (List.Mem.tail _ hc)) h2

/-- **Res(x − a, Π (x − b_i)) ≠ 0 when a differs from every b_i** (no zero divisors, 1 ≠ 0). -/
theorem res_prod_ne (hK : NoZD K) (h10 : ¬ K.one = K.zero) (a : R) (bs : List R)
    (h : ∀ b, b ∈ bs → ¬ K.add a (K.neg b) = K.zero) :
    ¬ det K (bs.length + 1) (sylv K bs.length [K.neg a, K.one] (prodLin K bs)) = K.zero := fun e =>
  prodX_ne K hK h10 a bs h ((ev_prodLin K a bs).symm.trans
    ((res_lin_root K bs.length a (prodLin K bs) (len_prodLin K bs)).2 e))

end LibResRoots

#print axioms LibResRoots.res_lin_lin
#print axioms LibResRoots.disc2_roots
#print axioms LibResRoots.disc3_roots
#print axioms LibResRoots.len_lgo
#print axioms LibResRoots.ev_lgo
#print axioms LibResRoots.len_prodLin
#print axioms LibResRoots.ev_prodLin
#print axioms LibResRoots.res_prod
#print axioms LibResRoots.prodX_ne
#print axioms LibResRoots.res_prod_ne
