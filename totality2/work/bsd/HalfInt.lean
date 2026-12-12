/-
  bsd/HalfInt.lean — T39 goal G906a4-3d2d-2: halving in the integer model. For a point P = (u/d², ·) of
  y² = x³ − n²x with u = α², u − nd² = β², u + nd² = γ² (trivial 2-descent image), put
      W := α² + αβ + αγ + βγ,      Z := (α + β)(α + γ)(β + γ).
  Then R = (W/d², Z/d³) is on the curve and 2R = P:
    half_on     Z² = W·(W² − n²d⁴)
    half_dbl    W² + n²d⁴ = 2αZ          (x(2R) = ((W² + n²d⁴)/(2Zd))² = (α/d)² = u/d²)
  (the integer form of bsd/Halve with n replaced by nd², via the cofactor identities). Lean 4 core plus lib/IntRing.
-/
import lib.IntRing

namespace HalfInt
open LibInt

def hW (α β γ : Int) : Int := α * α + α * β + α * γ + β * γ
def hZ (α β γ : Int) : Int := (α + β) * (α + γ) * (β + γ)

theorem half_on (α β γ n d : Int) (hβ : β * β = α * α - n * (d * d)) (hγ : γ * γ = α * α + n * (d * d)) :
    hZ α β γ * hZ α β γ = hW α β γ * (hW α β γ * hW α β γ - n * n * (d * d * (d * d))) := by
  have key : hZ α β γ * hZ α β γ - hW α β γ * (hW α β γ * hW α β γ - (α * α - β * β) * (α * α - β * β))
      = (γ * γ - (2 * (α * α) - β * β)) * ((α + β) * (α + β) * (α + γ) * (β + γ)) := by
    show (α + β) * (α + γ) * (β + γ) * ((α + β) * (α + γ) * (β + γ))
        - (α * α + α * β + α * γ + β * γ) * ((α * α + α * β + α * γ + β * γ) * (α * α + α * β + α * γ + β * γ)
          - (α * α - β * β) * (α * α - β * β))
      = (γ * γ - (2 * (α * α) - β * β)) * ((α + β) * (α + β) * (α + γ) * (β + γ))
    lib_int
  have h0 : γ * γ - (2 * (α * α) - β * β) = 0 := by rw [hβ, hγ]; lib_int
  have hd : α * α - β * β = n * (d * d) := by rw [hβ]; lib_int
  calc hZ α β γ * hZ α β γ
      = (hZ α β γ * hZ α β γ - hW α β γ * (hW α β γ * hW α β γ - (α * α - β * β) * (α * α - β * β)))
        + hW α β γ * (hW α β γ * hW α β γ - (α * α - β * β) * (α * α - β * β)) := by lib_int
    _ = (γ * γ - (2 * (α * α) - β * β)) * ((α + β) * (α + β) * (α + γ) * (β + γ))
        + hW α β γ * (hW α β γ * hW α β γ - (α * α - β * β) * (α * α - β * β)) := by rw [key]
    _ = hW α β γ * (hW α β γ * hW α β γ - n * n * (d * d * (d * d))) := by rw [h0, hd]; lib_int

theorem half_dbl (α β γ n d : Int) (hβ : β * β = α * α - n * (d * d)) (hγ : γ * γ = α * α + n * (d * d)) :
    hW α β γ * hW α β γ + n * n * (d * d * (d * d)) = 2 * α * hZ α β γ := by
  have key : hW α β γ * hW α β γ + (α * α - β * β) * (α * α - β * β) - 2 * α * hZ α β γ
      = -((γ * γ - (2 * (α * α) - β * β)) * ((α - β) * (α + β))) := by
    show (α * α + α * β + α * γ + β * γ) * (α * α + α * β + α * γ + β * γ) + (α * α - β * β) * (α * α - β * β)
        - 2 * α * ((α + β) * (α + γ) * (β + γ))
      = -((γ * γ - (2 * (α * α) - β * β)) * ((α - β) * (α + β)))
    lib_int
  have h0 : γ * γ - (2 * (α * α) - β * β) = 0 := by rw [hβ, hγ]; lib_int
  have hd : α * α - β * β = n * (d * d) := by rw [hβ]; lib_int
  calc hW α β γ * hW α β γ + n * n * (d * d * (d * d))
      = (hW α β γ * hW α β γ + (α * α - β * β) * (α * α - β * β) - 2 * α * hZ α β γ) + 2 * α * hZ α β γ := by
        rw [hd]; lib_int
    _ = -((γ * γ - (2 * (α * α) - β * β)) * ((α - β) * (α + β))) + 2 * α * hZ α β γ := by rw [key]
    _ = 2 * α * hZ α β γ := by rw [h0]; lib_int

end HalfInt

#print axioms HalfInt.half_on
#print axioms HalfInt.half_dbl
