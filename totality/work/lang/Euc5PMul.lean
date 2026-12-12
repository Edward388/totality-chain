/-
  lang/Euc5PMul — T49 (ℓ = 5, symbols step 16, u5 part): **products of primary elements are primary**.
  Prim(lift x) ⟺ (ev_D x)_2 = 0, and ev_D is multiplicative with (a, 0)(c, 0) = (ac, 0).
    prim_iff1, prim_iff2, prim_mul, prim_list
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Euc5PUnit

namespace Euc5PMul

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open Euc5Ev Euc5PUnit

theorem prim_iff1 (x : Int × Int × Int × Int) (hP : PrimAlpha1.Prim 3 (lift x)) : (evD x).2 = (ring 4).zero := by
  have h : (CycEis.phz (PrimAlpha1.D 3) 4 (PrimAlpha1.z 3) (lift x)).2 = (ring 4).zero := hP
  rw [phz_lift (PrimAlpha1.D 3) (PrimAlpha1.z 3) Euc5Prim.phi_D] at h
  exact h

theorem prim_iff2 (x : Int × Int × Int × Int) (h : (evD x).2 = (ring 4).zero) : PrimAlpha1.Prim 3 (lift x) :=
  Euc5Prim.prim_of x h

/-- **primary × primary is primary.** -/
theorem prim_mul (x y : Int × Int × Int × Int) (hx : PrimAlpha1.Prim 3 (lift x)) (hy : PrimAlpha1.Prim 3 (lift y)) :
    PrimAlpha1.Prim 3 (lift ((Cyclo5.cyc5 LibInt.intR).mul x y)) := by
  apply prim_iff2
  rw [evD_mul]
  show (ring 4).add ((ring 4).mul (evD x).1 (evD y).2) ((ring 4).mul (evD x).2 (evD y).1) = (ring 4).zero
  rw [prim_iff1 x hx, prim_iff1 y hy]
  lib_ring

/-- the product of a list in ℤ[ζ_5]. -/
def prodL : List (Int × Int × Int × Int) → Int × Int × Int × Int
  | [] => (Cyclo5.cyc5 LibInt.intR).one
  | x :: L => (Cyclo5.cyc5 LibInt.intR).mul x (prodL L)

/-- **a product of primary elements is primary.** -/
theorem prim_list : ∀ L : List (Int × Int × Int × Int), (∀ x, x ∈ L → PrimAlpha1.Prim 3 (lift x)) →
    PrimAlpha1.Prim 3 (lift (prodL L))
  | [], _ => prim_iff2 _ rfl
  | x :: L, h => prim_mul x (prodL L) (h x (List.Mem.head L)) (prim_list L (fun y hy => h y (List.Mem.tail x hy)))

end Euc5PMul

#print axioms Euc5PMul.prim_iff1
#print axioms Euc5PMul.prim_iff2
#print axioms Euc5PMul.prim_mul
#print axioms Euc5PMul.prodL
#print axioms Euc5PMul.prim_list
