/-
  lib/DiscProd.lean — T46 shared library: the discriminant of a product of split polynomials,
  disc(f g) = disc f · disc g · Res(f, g)²  (any commutative ring, f = Π(x − a_i), g = Π(x − b_j)).
    pm_app, pm_one, pm_swap      products over lists: append, constant one, exchange of a double product
    crs, dsq_app                 Π_(i<j)(c_i − c_j)² over as ++ bs = dsq as · dsq bs · Π_(a, b)(a − b)²
    prodD_sq                     Res(f, g)² = Π_(a, b)(a − b)²   (lib/ResPoisson.prodD)
    disc_mul                     Res(fg, (fg)') = (−1)^tri · dsq(as) · dsq(bs) · Res(f, g)²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResDisc

namespace LibDiscProd
open DetChain LibRing LibDet LibPoly LibSylvRes LibPolyDer LibResRoots LibResPoisson LibResDisc

variable {R : Type} (K : CRing R)

theorem pm_app (φ : R → R) (l2 : List R) : ∀ l1 : List R, pm K φ (l1 ++ l2) = K.mul (pm K φ l1) (pm K φ l2)
  | [] => by show pm K φ l2 = K.mul K.one (pm K φ l2); lib_ring
  | b :: l1 => by
    show K.mul (φ b) (pm K φ (l1 ++ l2)) = K.mul (K.mul (φ b) (pm K φ l1)) (pm K φ l2)
    rw [pm_app φ l2 l1]; lib_ring

theorem pm_one : ∀ l : List R, pm K (fun _ => K.one) l = K.one
  | [] => rfl
  | _ :: l => by show K.mul K.one (pm K (fun _ => K.one) l) = K.one; rw [pm_one l]; lib_ring

theorem pm_swap (φ : R → R → R) (bs : List R) : ∀ as : List R,
    pm K (fun a => pm K (fun b => φ a b) bs) as = pm K (fun b => pm K (fun a => φ a b) as) bs
  | [] => (pm_one K bs).symm
  | a :: as => by
    show K.mul (pm K (fun b => φ a b) bs) (pm K (fun a => pm K (fun b => φ a b) bs) as) = _
    rw [pm_swap φ bs as, ← pm_mul]
    rfl

/-- Π_(a ∈ as) Π_(b ∈ bs) (a − b)². -/
def crs (as bs : List R) : R :=
  pm K (fun a => pm K (fun b => K.mul (K.add a (K.neg b)) (K.add a (K.neg b))) bs) as

theorem dsq_app (bs : List R) : ∀ as : List R, dsq K (as ++ bs) = K.mul (K.mul (dsq K as) (dsq K bs)) (crs K as bs)
  | [] => by show dsq K bs = K.mul (K.mul K.one (dsq K bs)) (pm K _ []); show _ = K.mul (K.mul K.one _) K.one; lib_ring
  | a :: as => by
    show K.mul (pm K _ (as ++ bs)) (dsq K (as ++ bs))
      = K.mul (K.mul (K.mul (pm K _ as) (dsq K as)) (dsq K bs)) (K.mul (pm K _ bs) (crs K as bs))
    rw [pm_app, dsq_app bs as]; lib_ring

/-- **Res(Π(x − a), Π(x − b))² = Π_(a, b)(a − b)².** -/
theorem prodD_sq (as : List R) : ∀ bs : List R, K.mul (prodD K as bs) (prodD K as bs) = crs K as bs := by
  intro bs
  have h1 : ∀ bs : List R, prodD K as bs = pm K (fun b => pm K (fun a => K.add b (K.neg a)) as) bs := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      show K.mul (LibPolyFactor.prodX K b as) (prodD K as bs) = K.mul _ _
      rw [ih, prodX_pm]
  rw [h1, ← pm_mul]
  refine (pm_congr K _ (fun b => pm K (fun a => K.mul (K.add a (K.neg b)) (K.add a (K.neg b))) as) bs (fun b _ => ?_)).trans
    (pm_swap K (fun a b => K.mul (K.add a (K.neg b)) (K.add a (K.neg b))) bs as).symm
  rw [← pm_mul]
  exact pm_congr K _ _ as (fun a _ => by lib_ring)

/-- **disc(f g) = disc f · disc g · Res(f, g)²** for f = Π(x − a_i), g = Π(x − b_j) (as Res(F, F′) with sign). -/
theorem disc_mul (a : R) (as : List R) (b : R) (bs : List R) :
    det K ((as ++ b :: bs).length + ((as ++ b :: bs).length + 1))
      (sylv K (as ++ b :: bs).length (prodLin K (a :: (as ++ b :: bs))) (der K (prodLin K (a :: (as ++ b :: bs)))))
      = K.mul (sg K (tri (a :: (as ++ b :: bs))))
          (K.mul (K.mul (dsq K (a :: as)) (dsq K (b :: bs)))
            (K.mul (det K ((b :: bs).length + (a :: as).length) (sylv K (b :: bs).length (prodLin K (a :: as)) (prodLin K (b :: bs))))
                   (det K ((b :: bs).length + (a :: as).length) (sylv K (b :: bs).length (prodLin K (a :: as)) (prodLin K (b :: bs)))))) := by
  rw [res_disc_split, res_split, prodD_sq]
  exact congrArg (K.mul _) (dsq_app K (b :: bs) (a :: as))

end LibDiscProd

#print axioms LibDiscProd.pm_app
#print axioms LibDiscProd.pm_one
#print axioms LibDiscProd.pm_swap
#print axioms LibDiscProd.dsq_app
#print axioms LibDiscProd.prodD_sq
#print axioms LibDiscProd.disc_mul
