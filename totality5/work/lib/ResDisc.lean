/-
  lib/ResDisc.lean — T46 shared library: for split monic f = Π_i (x − a_i) (any commutative ring)
      Res(f, f') = (−1)^(m(m−1)/2) Π_(i<j) (a_i − a_j)²
  with the exponent tri L = Σ_k (number of later roots) = m(m−1)/2 and dsq L = Π_(i<j) (a_i − a_j)² defined by recursion.
    pm, pm_mul, pm_congr, pm_neg     products over a list
    prodF_pm, prodX_pm               the products of lib/ResPoisson and lib/PolyFactor as pm
    tri, dsq                         sign exponent and squared Vandermonde product
    der_prod_split                   Π_i f'(a_i) = (−1)^(tri) dsq
    res_disc_split                   Res(f, f') = (−1)^(tri) dsq   (at least one root)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResDerProd

namespace LibResDisc
open DetChain LibRing LibDet LibPoly LibSylvRes LibResRoots LibResPoisson LibPolyDer LibPolyFactor LibResSwap

variable {R : Type} (K : CRing R)

def pm (φ : R → R) : List R → R
  | [] => K.one
  | b :: l => K.mul (φ b) (pm φ l)

theorem pm_mul (φ ψ : R → R) : ∀ l : List R, pm K (fun b => K.mul (φ b) (ψ b)) l = K.mul (pm K φ l) (pm K ψ l)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | b :: l => by
    show K.mul (K.mul (φ b) (ψ b)) (pm K _ l) = K.mul (K.mul (φ b) (pm K φ l)) (K.mul (ψ b) (pm K ψ l))
    rw [pm_mul φ ψ l]; lib_ring

theorem pm_congr (φ ψ : R → R) : ∀ l : List R, (∀ b, b ∈ l → φ b = ψ b) → pm K φ l = pm K ψ l
  | [], _ => rfl
  | b :: l, h => by
    show K.mul (φ b) (pm K φ l) = K.mul (ψ b) (pm K ψ l)
    rw [h b (List.Mem.head _), pm_congr φ ψ l (fun c hc => h c (List.Mem.tail _ hc))]

theorem pm_neg (φ : R → R) : ∀ l : List R, pm K (fun b => K.neg (φ b)) l = K.mul (sg K l.length) (pm K φ l)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | b :: l => by
    show K.mul (K.neg (φ b)) (pm K _ l) = K.mul (K.mul (sg K l.length) (K.neg K.one)) (K.mul (φ b) (pm K φ l))
    rw [pm_neg φ l]; lib_ring

theorem prodF_pm (p : List R) : ∀ l : List R, prodF K p l = pm K (fun b => ev K p b) l
  | [] => rfl
  | b :: l => by show K.mul _ (prodF K p l) = K.mul _ (pm K _ l); rw [prodF_pm p l]

theorem prodX_pm (a : R) : ∀ l : List R, prodX K a l = pm K (fun b => K.add a (K.neg b)) l
  | [] => rfl
  | b :: l => by show K.mul _ (prodX K a l) = K.mul _ (pm K _ l); rw [prodX_pm a l]; rfl

def tri : List R → Nat
  | [] => 0
  | _ :: as => as.length + tri as

def dsq : List R → R
  | [] => K.one
  | a :: as => K.mul (pm K (fun b => K.mul (K.add a (K.neg b)) (K.add a (K.neg b))) as) (dsq as)

/-- **Π_i f'(a_i) = (−1)^(m(m−1)/2) Π_(i<j) (a_i − a_j)².** -/
theorem der_prod_split : ∀ L : List R,
    prodF K (der K (prodLin K L)) L = K.mul (sg K (tri L)) (dsq K L)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | a :: as => by
    show K.mul (ev K (der K (lmul K a (prodLin K as))) a) (prodF K (der K (lmul K a (prodLin K as))) as)
      = K.mul (sg K (as.length + tri as)) (K.mul (pm K _ as) (dsq K as))
    have h1 : ev K (der K (lmul K a (prodLin K as))) a = pm K (fun b => K.add a (K.neg b)) as := by
      rw [LibResDerProd.ev_der_lmul, ev_prodLin, prodX_pm]; lib_ring
    have h2 : prodF K (der K (lmul K a (prodLin K as))) as
        = K.mul (pm K (fun b => K.add b (K.neg a)) as) (prodF K (der K (prodLin K as)) as) := by
      rw [prodF_pm, prodF_pm, ← pm_mul]
      exact pm_congr K _ _ as (fun b hb => by
        rw [LibResDerProd.ev_der_lmul, ev_prodLin, LibResDerProd.prodX_mem K b as hb]; lib_ring)
    rw [h1, h2, der_prod_split as]
    have h3 : K.mul (pm K (fun b => K.add a (K.neg b)) as) (pm K (fun b => K.add b (K.neg a)) as)
        = K.mul (sg K as.length) (pm K (fun b => K.mul (K.add a (K.neg b)) (K.add a (K.neg b))) as) := by
      rw [← pm_mul, ← pm_neg]
      exact pm_congr K _ _ as (fun b _ => by lib_ring)
    calc K.mul (pm K (fun b => K.add a (K.neg b)) as)
          (K.mul (pm K (fun b => K.add b (K.neg a)) as) (K.mul (sg K (tri as)) (dsq K as)))
        = K.mul (K.mul (pm K (fun b => K.add a (K.neg b)) as) (pm K (fun b => K.add b (K.neg a)) as))
            (K.mul (sg K (tri as)) (dsq K as)) := by lib_ring
      _ = K.mul (K.mul (sg K as.length) (pm K (fun b => K.mul (K.add a (K.neg b)) (K.add a (K.neg b))) as))
            (K.mul (sg K (tri as)) (dsq K as)) := by rw [h3]
      _ = _ := by rw [sg_add]; lib_ring

/-- **Res(f, f') = (−1)^(m(m−1)/2) Π_(i<j) (a_i − a_j)²** for f = Π_i (x − a_i). -/
theorem res_disc_split (a : R) (as : List R) :
    det K (as.length + (as.length + 1)) (sylv K as.length (prodLin K (a :: as)) (der K (prodLin K (a :: as))))
      = K.mul (sg K (tri (a :: as))) (dsq K (a :: as)) := by
  rw [LibResDerSplit.res_der_split, der_prod_split]

end LibResDisc

#print axioms LibResDisc.pm_mul
#print axioms LibResDisc.pm_congr
#print axioms LibResDisc.pm_neg
#print axioms LibResDisc.prodF_pm
#print axioms LibResDisc.prodX_pm
#print axioms LibResDisc.der_prod_split
#print axioms LibResDisc.res_disc_split
