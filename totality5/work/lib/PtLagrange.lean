/-
  lib/PtLagrange.lean — T46 shared library: polynomial interpolation in the polynomial ring Pt K of
  lib/PolyCRing, over a commutative ring without zero divisors, with 1 ≠ 0 and an inverse on nonzero
  elements (a field given constructively by inv with x ≠ 0 ⇒ x inv x = 1). Newton form:
    interp inv y l       interp [] = 0,  interp (a :: l) = P + c Π_{b ∈ l} (x − b),  c = (y a − P(a)) / Π (a − b)
    small_mono           deg r < d  ⇒  deg r < d + 1
    evP_prodLin_ne       a ∉ l  ⇒  Π_{b ∈ l} (a − b) ≠ 0
    interp_val           l distinct  ⇒  interp(b) = y b for every b ∈ l
    interp_small         deg interp < |l|
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtMonicProd
import lib.PtSmallLen

namespace LibPtLagrange
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtFactor
  LibPtRoots LibPtDivMonic LibPtSmallLen LibPtMonicProd

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- Newton interpolation of y on the points l. -/
def interp (inv : R → R) (y : R → R) : List R → Pt K
  | [] => (polyR K).zero
  | a :: l => (polyR K).add (interp inv y l)
      ((polyR K).mul (Cp K (K.mul (K.add (y a) (K.neg (evP K a (interp inv y l)))) (inv (evP K a (prodLin K l)))))
        (prodLin K l))

theorem small_mono (d : Nat) (r : Pt K) (h : Small K d r) : Small K (d + 1) r :=
  fun j hj => h j (Nat.le_of_succ_le hj)

theorem evP_prodLin_ne (hK : NoZD K) (h10 : K.one ≠ K.zero) (a : R) :
    ∀ l : List R, (∀ b, b ∈ l → b ≠ a) → evP K a (prodLin K l) ≠ K.zero
  | [], _ => by rw [show prodLin K ([] : List R) = (polyR K).one from rfl, evP_one]; exact h10
  | b :: l, hl => by
    show evP K a ((polyR K).mul (linT K b) (prodLin K l)) ≠ K.zero
    rw [evP_mul, evP_linT_at]
    intro h0
    cases hK _ _ h0 with
    | inl h1 => exact sub_ne K b a (fun e => hl b (List.Mem.head l) e.symm) h1
    | inr h1 => exact evP_prodLin_ne hK h10 a l (fun c hc => hl c (List.Mem.tail b hc)) h1

/-- **The interpolant takes the prescribed values.** -/
theorem interp_val (hK : NoZD K) (h10 : K.one ≠ K.zero) (inv : R → R)
    (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one) (y : R → R) :
    ∀ l : List R, Dist l → ∀ b, b ∈ l → evP K b (interp K inv y l) = y b
  | a :: l, hd, b, hb => by
    show evP K b ((polyR K).add (interp K inv y l) ((polyR K).mul (Cp K _) (prodLin K l))) = y b
    rw [evP_add, evP_mul, evP_C]
    cases hb with
    | head =>
      have hD := hinv _ (evP_prodLin_ne K hK h10 a l hd.1)
      have t : K.add (evP K a (interp K inv y l))
          (K.mul (K.mul (K.add (y a) (K.neg (evP K a (interp K inv y l)))) (inv (evP K a (prodLin K l))))
            (evP K a (prodLin K l)))
          = K.add (evP K a (interp K inv y l)) (K.mul (K.add (y a) (K.neg (evP K a (interp K inv y l))))
            (K.mul (evP K a (prodLin K l)) (inv (evP K a (prodLin K l))))) := by lib_ring
      rw [t, hD]; lib_ring
    | tail _ h =>
      rw [interp_val hK h10 inv hinv y l hd.2 b h, evP_prodLin K l b h]; lib_ring

/-- **deg interp < |l|.** -/
theorem interp_small (h10 : K.one ≠ K.zero) (inv : R → R) (y : R → R) :
    ∀ l : List R, Small K l.length (interp K inv y l)
  | [] => small_zero K 0
  | _ :: l => small_add K (l.length + 1) _ _ (small_mono K _ _ (interp_small h10 inv y l))
      (small_Cmul K _ _ _ (fun j hj => (monic_prodLin K h10 l).2 j hj))

end LibPtLagrange

#print axioms LibPtLagrange.small_mono
#print axioms LibPtLagrange.evP_prodLin_ne
#print axioms LibPtLagrange.interp_val
#print axioms LibPtLagrange.interp_small
