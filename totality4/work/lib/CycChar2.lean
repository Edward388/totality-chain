/-
  lib/CycChar2.lean — T46 shared library, cycle 368 (G42): character orthogonality on ℤ/N × ℤ/M (2D lattice Fourier).

  Integral domain L, ζ of order N (ζζ' = 1), ξ of order M (ξξ' = 1),  χ_{a,b}(x, y) = χ_a(x) χ_b(y):
    sum_prod       Σ_x Σ_y A(x)B(y) = (Σ A)(Σ B)
    orth2          Σ_{x<N} Σ_{y<M} χ_{a,b}(x,y) χ̄_{c,d}(x,y) = (N[a = c])(M[b = d])
  Lean 4 core only, no axioms.
-/
import lib.Parseval

namespace LibCycChar2
open DetChain LibRing LibSum LibSemi LibLegSum LibOrd LibCycChar

variable {L : Type} (K : CRing L)

theorem sum_prod {A B : Type} (f : A → L) (g : B → L) (l : List A) (m : List B) :
    sum (toSemi K) (fun x => sum (toSemi K) (fun y => K.mul (f x) (g y)) m) l
      = K.mul (sum (toSemi K) f l) (sum (toSemi K) g m) := by
  refine Eq.trans ?_ (sum_mul (toSemi K) _ _ _).symm
  apply sum_ext (toSemi K); intro x
  exact (mul_sum (toSemi K) _ _ _).symm

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N M : Nat} {ζ ζ' ξ ξ' : L}
  (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one) (hx : IsOrd (toSemi K) ξ M) (hxx : K.mul ξ ξ' = K.one)

include hK h10 hz hzz hx hxx in
/-- **Σ_{x,y} χ_{a,b} χ̄_{c,d} = (N[a = c])(M[b = d]).** -/
theorem orth2 {a b c d : Nat} (ha : a < N) (hc : c < N) (hb : b < M) (hd : d < M) :
    sum (toSemi K) (fun x => sum (toSemi K) (fun y =>
      K.mul (K.mul (chi K ζ a x) (chi K ξ b y)) (K.mul (chi K ζ' c x) (chi K ξ' d y))) (rng M)) (rng N)
      = K.mul (K.mul (indK (toSemi K) (decide (a = c))) (castN K N)) (K.mul (indK (toSemi K) (decide (b = d))) (castN K M)) := by
  rw [← row_orth K hK h10 hz hzz ha hc, ← row_orth K hK h10 hx hxx hb hd, ← sum_prod]
  apply sum_ext (toSemi K); intro x
  apply sum_ext (toSemi K); intro y
  lib_ring

end LibCycChar2

#print axioms LibCycChar2.sum_prod
#print axioms LibCycChar2.orth2
