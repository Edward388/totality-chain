/-
  ym/HeatDec — T45, G44 (first exact piece): the decimation part of the 4D Migdal step maps the heat-kernel family
  exactly: a_n = (n+1) q^{n(n+2)} ↦ (n+1) (q⁴)^{n(n+2)} (decM, c ↦ c⁴/(n+1)³), i.e. s ↦ 4s for q = e^{−s}.
  Lean 4 core only, no axioms.
-/
import ym.MigdalCone
import ym.IdThmR

namespace HeatDec

open YMChain LinkIntegral SU2Char MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- heat-kernel list from index m: entries (n+1) q^{n(n+2)}, n = m, m+1, …, m+L−1 -/
def heat (q : R) : Nat → Nat → List R
  | _, 0 => []
  | m, L + 1 => K.mul (cN K (m + 1)) (pwR K q (m * (m + 2))) :: heat q (m + 1) L

theorem pw_mul_pw (a b : R) : ∀ k, pwR K (K.mul a b) k = K.mul (pwR K a k) (pwR K b k)
  | 0 => by show K.one = K.mul K.one K.one; rw [K.one_mul]
  | k + 1 => by
    show K.mul (pwR K (K.mul a b) k) (K.mul a b) = K.mul (K.mul (pwR K a k) a) (K.mul (pwR K b k) b)
    rw [pw_mul_pw a b k]; lib_ring

/-- **decimation is exact on heat kernels** (n+1 ≠ 0) -/
theorem decM_heat (h10 : K.one ≠ K.zero) (h1 : O.le K.zero K.one) (q : R) :
    ∀ m L, decM K O F m (heat K q m L) = heat K (pwR K q 4) m L
  | _, 0 => rfl
  | m, L + 1 => by
    show K.mul (pwR K (K.mul (cN K (m + 1)) (pwR K q (m * (m + 2)))) 4) (pwR K (F.inv (cN K (m + 1))) 3) :: _
      = K.mul (cN K (m + 1)) (pwR K (pwR K q 4) (m * (m + 2))) :: _
    rw [decM_heat h10 h1 q (m + 1) L]
    congr 1
    have ne : cN K (m + 1) ≠ K.zero := IdThmR.cN_pos K O h1 h10 m
    have hi := F.mul_inv _ ne
    rw [pw_mul_pw, Migdal.pw_pw, Migdal.pw_pw, show m * (m + 2) * 4 = 4 * (m * (m + 2)) by lib_nat]
    generalize pwR K q (4 * (m * (m + 2))) = X
    generalize F.inv (cN K (m + 1)) = ic at hi ⊢
    generalize cN K (m + 1) = c at hi ⊢
    show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one c) c) c) c) X) (K.mul (K.mul (K.mul K.one ic) ic) ic) = K.mul c X
    have e : K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one c) c) c) c) X) (K.mul (K.mul (K.mul K.one ic) ic) ic)
        = K.mul (K.mul c X) (K.mul (K.mul (K.mul c ic) (K.mul c ic)) (K.mul c ic)) := by lib_ring
    rw [e, hi]; lib_ring

end HeatDec

#print axioms HeatDec.decM_heat
