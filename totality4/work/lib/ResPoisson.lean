/-
  lib/ResPoisson.lean — T46 shared library: the Poisson product formula for resultants against a split polynomial
  (any commutative ring).
    prodF            Π_(b ∈ bs) f(b)
    res_poisson      Res(f, Π_j (x − b_j)) = Π_j f(b_j)
    res_poisson_c    Res(f, c · Π_j (x − b_j)) = c^m Π_j f(b_j)        (deg f = m)
    res_split        Res(Π_i (x − a_i), Π_j (x − b_j)) = Π_j Π_i (b_j − a_i)
    prodF_ne, res_split_ne   no zero divisors, 1 ≠ 0, a_i ≠ b_j for all i, j ⇒ Res ≠ 0
    res_split_zero   some a_i = b_j ⇒ Res = 0
    mulLins, len_mulLins, res_mulLins   Res(f, Π_j (x − b_j) · g) = Π_j f(b_j) · Res(f, g)
    prodD, prodF_lin, prodX_zero, prodD_zero   helpers
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResMulB
import lib.SylvScal
import lib.Fermat

namespace LibResPoisson
open DetChain LibRing LibDet LibPoly LibSylvRes LibResRoots LibResMulB

variable {R : Type} (K : CRing R)

def prodF (f : List R) : List R → R
  | [] => K.one
  | b :: bs => K.mul (ev K f b) (prodF f bs)

/-- **Res(f, Π (x − b_j)) = Π f(b_j).** -/
theorem res_poisson (m : Nat) (f : List R) (hf : f.length = m + 1) : ∀ bs : List R,
    det K (bs.length + m) (sylv K bs.length f (prodLin K bs)) = prodF K f bs
  | [] => by
    show det K (0 + m) (sylv K 0 f [K.one]) = K.one
    rw [LibSylvScal.res_const]; exact LibFermat.pw_one K m
  | b :: bs => by
    show det K ((bs.length + 1) + m) (sylv K (bs.length + 1) f (lmul K b (prodLin K bs))) = K.mul (ev K f b) (prodF K f bs)
    rw [res_mul_lin K m bs.length f (prodLin K bs) b hf (len_prodLin K bs), res_poisson m f hf bs]

/-- **Res(f, c · Π (x − b_j)) = c^m Π f(b_j).** -/
theorem res_poisson_c (m : Nat) (f : List R) (hf : f.length = m + 1) (c : R) (bs : List R) :
    det K (bs.length + m) (sylv K bs.length f (mulC K c (prodLin K bs))) = K.mul (pw K c m) (prodF K f bs) := by
  rw [LibSylvScal.res_scal_g, res_poisson K m f hf bs]

/-- Π_j Π_i (b_j − a_i). -/
def prodD (as : List R) : List R → R
  | [] => K.one
  | b :: bs => K.mul (LibPolyFactor.prodX K b as) (prodD as bs)

theorem prodF_lin (as : List R) : ∀ bs : List R, prodF K (prodLin K as) bs = prodD K as bs
  | [] => rfl
  | b :: bs => by
    show K.mul (ev K (prodLin K as) b) (prodF K (prodLin K as) bs) = K.mul (LibPolyFactor.prodX K b as) (prodD K as bs)
    rw [ev_prodLin, prodF_lin as bs]

/-- **Res(Π (x − a_i), Π (x − b_j)) = Π_j Π_i (b_j − a_i).** -/
theorem res_split (as bs : List R) :
    det K (bs.length + as.length) (sylv K bs.length (prodLin K as) (prodLin K bs)) = prodD K as bs := by
  rw [res_poisson K as.length (prodLin K as) (len_prodLin K as) bs, prodF_lin]

theorem prodD_ne (hK : NoZD K) (h10 : ¬ K.one = K.zero) (as : List R) : ∀ bs : List R,
    (∀ a b, a ∈ as → b ∈ bs → ¬ K.add b (K.neg a) = K.zero) → ¬ prodD K as bs = K.zero
  | [], _ => h10
  | b :: bs, h => fun e => by
    cases hK _ _ e with
    | inl h1 => exact prodX_ne K hK h10 b as (fun a ha => h a b ha (List.Mem.head _)) h1
    | inr h2 => exact prodD_ne hK h10 as bs (fun a c ha hc => h a c ha (List.Mem.tail _ hc)) h2

/-- **Distinct roots give a nonzero resultant** (no zero divisors, 1 ≠ 0). -/
theorem res_split_ne (hK : NoZD K) (h10 : ¬ K.one = K.zero) (as bs : List R)
    (h : ∀ a b, a ∈ as → b ∈ bs → ¬ K.add b (K.neg a) = K.zero) :
    ¬ det K (bs.length + as.length) (sylv K bs.length (prodLin K as) (prodLin K bs)) = K.zero := by
  rw [res_split]; exact prodD_ne K hK h10 as bs h

theorem prodX_zero (b : R) : ∀ as : List R, b ∈ as → LibPolyFactor.prodX K b as = K.zero
  | _ :: as, List.Mem.head _ => by
    show K.mul (K.add b (K.neg b)) _ = K.zero; lib_ring
  | a :: as, List.Mem.tail _ h => by
    show K.mul (K.add b (K.neg a)) (LibPolyFactor.prodX K b as) = K.zero
    rw [prodX_zero b as h]; lib_ring

theorem prodD_zero (as : List R) (c : R) (hc : c ∈ as) : ∀ bs : List R, c ∈ bs → prodD K as bs = K.zero
  | _ :: bs, List.Mem.head _ => by
    show K.mul (LibPolyFactor.prodX K c as) (prodD K as bs) = K.zero
    rw [prodX_zero K c as hc]; lib_ring
  | b :: bs, List.Mem.tail _ h => by
    show K.mul (LibPolyFactor.prodX K b as) (prodD K as bs) = K.zero
    rw [prodD_zero as c hc bs h]; lib_ring

/-- **A common root makes the resultant vanish.** -/
theorem res_split_zero (as bs : List R) (c : R) (ha : c ∈ as) (hb : c ∈ bs) :
    det K (bs.length + as.length) (sylv K bs.length (prodLin K as) (prodLin K bs)) = K.zero := by
  rw [res_split]; exact prodD_zero K as c ha bs hb

/-- Π_j (x − b_j) · g as a coefficient list. -/
def mulLins (g : List R) : List R → List R
  | [] => g
  | b :: bs => lmul K b (mulLins g bs)

theorem len_mulLins (g : List R) : ∀ bs : List R, (mulLins K g bs).length = g.length + bs.length
  | [] => rfl
  | b :: bs => (LibResRoots.len_lgo K b (mulLins K g bs) K.zero).trans (congrArg Nat.succ (len_mulLins g bs))

/-- **Res(f, Π (x − b_j) · g) = Π f(b_j) · Res(f, g).** -/
theorem res_mulLins (m n : Nat) (f g : List R) (hf : f.length = m + 1) (hg : g.length = n + 1) : ∀ bs : List R,
    det K ((n + bs.length) + m) (sylv K (n + bs.length) f (mulLins K g bs))
      = K.mul (prodF K f bs) (det K (n + m) (sylv K n f g))
  | [] => by show det K (n + m) (sylv K n f g) = K.mul K.one (det K (n + m) (sylv K n f g)); lib_ring
  | b :: bs => by
    show det K ((n + bs.length + 1) + m) (sylv K (n + bs.length + 1) f (lmul K b (mulLins K g bs))) = _
    rw [res_mul_lin K m (n + bs.length) f (mulLins K g bs) b hf
      ((len_mulLins K g bs).trans (by rw [hg]; lib_nat)), res_mulLins m n f g hf hg bs]
    show _ = K.mul (K.mul (ev K f b) (prodF K f bs)) _; lib_ring

end LibResPoisson

#print axioms LibResPoisson.res_poisson
#print axioms LibResPoisson.res_poisson_c
#print axioms LibResPoisson.prodF_lin
#print axioms LibResPoisson.res_split
#print axioms LibResPoisson.prodD_ne
#print axioms LibResPoisson.res_split_ne
#print axioms LibResPoisson.prodX_zero
#print axioms LibResPoisson.prodD_zero
#print axioms LibResPoisson.res_split_zero
#print axioms LibResPoisson.len_mulLins
#print axioms LibResPoisson.res_mulLins
