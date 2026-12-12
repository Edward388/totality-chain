/-
  lang/Split11p — T51 / G4 (b2), (E1b uniform) tool (U1a): **the splitting Λ/pΛ ≅ M₂(𝔽_p)** for the maximal order
  Λ = O + Oj of B_(11,∞) (O = ℤ[θ], θ = (1 + i)/2, i² = −11, j² = −1, j i = −i j).
  In a commutative ring with α² + 11β² = −1 put I = [[0, −11], [1, 0]], J = [[α, 11β], [β, −α]] and, for
  x = a₁ + a₂θ + (b₁ + b₂θ) j, the matrix Y(x) = 2·(image of x) with p = 2a₁ + a₂, q = a₂, r = 2b₁ + b₂, s = b₂:
    Y = [[p + rα − 11sβ, −11q + 11(rβ + sα)], [q + sα + rβ, p + 11sβ − rα]].
  Then (det_Y) det Y = p² + 11q² − (r² + 11s²)(α² + 11β²) = 4(N(a₁ + a₂θ) + N(b₁ + b₂θ)) — the reduced norm is the
  determinant; and (coords) with 2 and 11 invertible the coordinates are linear in the entries of Y, so Y = 0 ⇒ x ≡ 0.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.RingTac

namespace Split11p

open LibRing (castZ)

variable {R : Type} (K : DetChain.CRing R)

/-- the four entries of Y. -/
def y11 (al be p r s : R) : R := K.add (K.add p (K.mul r al)) (K.mul (castZ K (-11)) (K.mul s be))
def y12 (al be q r s : R) : R :=
  K.add (K.mul (castZ K (-11)) q) (K.mul (castZ K 11) (K.add (K.mul r be) (K.mul s al)))
def y21 (al be q r s : R) : R := K.add (K.add q (K.mul s al)) (K.mul r be)
def y22 (al be p r s : R) : R := K.add (K.add p (K.mul (castZ K 11) (K.mul s be))) (K.neg (K.mul r al))

/-- **det Y = p² + 11q² − (r² + 11s²)(α² + 11β²).** -/
theorem det_Y (al be p q r s : R) :
    K.add (K.mul (y11 K al be p r s) (y22 K al be p r s)) (K.neg (K.mul (y12 K al be q r s) (y21 K al be q r s)))
      = K.add (K.add (K.mul p p) (K.mul (castZ K 11) (K.mul q q)))
          (K.neg (K.mul (K.add (K.mul r r) (K.mul (castZ K 11) (K.mul s s)))
            (K.add (K.mul al al) (K.mul (castZ K 11) (K.mul be be))))) := by
  unfold y11 y12 y21 y22
  lib_ring

/-- **with α² + 11β² = −1: det Y = 4 (N α + N β)** (p = 2a₁ + a₂, q = a₂, r = 2b₁ + b₂, s = b₂). -/
theorem det_norm (al be a1 a2 b1 b2 : R)
    (hab : K.add (K.add (K.mul al al) (K.mul (castZ K 11) (K.mul be be))) K.one = K.zero) :
    K.add (K.mul (y11 K al be (K.add (K.mul (castZ K 2) a1) a2) (K.add (K.mul (castZ K 2) b1) b2) b2)
        (y22 K al be (K.add (K.mul (castZ K 2) a1) a2) (K.add (K.mul (castZ K 2) b1) b2) b2))
      (K.neg (K.mul (y12 K al be a2 (K.add (K.mul (castZ K 2) b1) b2) b2) (y21 K al be a2 (K.add (K.mul (castZ K 2) b1) b2) b2)))
      = K.mul (castZ K 4) (K.add (K.add (K.add (K.mul a1 a1) (K.mul a1 a2)) (K.mul (castZ K 3) (K.mul a2 a2)))
          (K.add (K.add (K.mul b1 b1) (K.mul b1 b2)) (K.mul (castZ K 3) (K.mul b2 b2)))) := by
  rw [det_Y]
  have e : K.add (K.mul al al) (K.mul (castZ K 11) (K.mul be be)) = K.neg K.one := by
    rw [show K.add (K.mul al al) (K.mul (castZ K 11) (K.mul be be))
        = K.add (K.add (K.add (K.mul al al) (K.mul (castZ K 11) (K.mul be be))) K.one) (K.neg K.one) by lib_ring, hab]
    lib_ring
  rw [e]
  lib_ring

/-- **the coordinates from the entries** (h2 = 1/2, h11 = 1/11, α² + 11β² = −1). -/
theorem coords (al be p q r s h2 h11 : R) (hh2 : K.mul (castZ K 2) h2 = K.one) (hh11 : K.mul (castZ K 11) h11 = K.one)
    (hab : K.add (K.add (K.mul al al) (K.mul (castZ K 11) (K.mul be be))) K.one = K.zero) :
    p = K.mul h2 (K.add (y11 K al be p r s) (y22 K al be p r s)) ∧
    q = K.mul h2 (K.add (y21 K al be q r s) (K.neg (K.mul h11 (y12 K al be q r s)))) ∧
    r = K.neg (K.add (K.mul al (K.mul h2 (K.add (y11 K al be p r s) (K.neg (y22 K al be p r s)))))
          (K.mul (castZ K 11) (K.mul be (K.mul h2 (K.add (y21 K al be q r s) (K.mul h11 (y12 K al be q r s))))))) ∧
    s = K.add (K.mul be (K.mul h2 (K.add (y11 K al be p r s) (K.neg (y22 K al be p r s)))))
          (K.neg (K.mul al (K.mul h2 (K.add (y21 K al be q r s) (K.mul h11 (y12 K al be q r s)))))) := by
  unfold y11 y12 y21 y22
  -- U = h2 (y21 + h11 y12) = sα + rβ, V = h2 (y11 − y22) = rα − 11 sβ
  have eU : K.mul h2 (K.add (K.add (K.add q (K.mul s al)) (K.mul r be))
      (K.mul h11 (K.add (K.mul (castZ K (-11)) q) (K.mul (castZ K 11) (K.add (K.mul r be) (K.mul s al))))))
      = K.add (K.mul s al) (K.mul r be) := by
    calc _ = K.add (K.mul (K.mul (castZ K 2) h2) (K.add (K.mul s al) (K.mul r be)))
            (K.mul h2 (K.mul (K.add (K.mul (castZ K 11) h11) (K.neg K.one))
              (K.add (K.neg q) (K.add (K.mul r be) (K.mul s al))))) := by lib_ring
      _ = K.add (K.mul s al) (K.mul r be) := by rw [hh2, hh11]; lib_ring
  have eV : K.mul h2 (K.add (K.add (K.add p (K.mul r al)) (K.mul (castZ K (-11)) (K.mul s be)))
      (K.neg (K.add (K.add p (K.mul (castZ K 11) (K.mul s be))) (K.neg (K.mul r al)))))
      = K.add (K.mul r al) (K.mul (castZ K (-11)) (K.mul s be)) := by
    calc _ = K.mul (K.mul (castZ K 2) h2) (K.add (K.mul r al) (K.mul (castZ K (-11)) (K.mul s be))) := by lib_ring
      _ = _ := by rw [hh2]; lib_ring
  have eX : K.add (K.mul al al) (K.mul (castZ K 11) (K.mul be be)) = K.neg K.one := by
    rw [show K.add (K.mul al al) (K.mul (castZ K 11) (K.mul be be))
        = K.add (K.add (K.add (K.mul al al) (K.mul (castZ K 11) (K.mul be be))) K.one) (K.neg K.one) by lib_ring, hab]
    lib_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc p = K.mul (K.mul (castZ K 2) h2) p := by rw [hh2]; lib_ring
      _ = _ := by lib_ring
  · calc q = K.add (K.mul (K.mul (castZ K 2) h2) q)
          (K.mul h2 (K.mul (K.add (K.mul (castZ K 11) h11) (K.neg K.one)) (K.add q (K.neg (K.add (K.mul r be) (K.mul s al))))))
          := by rw [hh2, hh11]; lib_ring
      _ = _ := by lib_ring
  · rw [eU, eV]
    calc r = K.neg (K.mul r (K.add (K.mul al al) (K.mul (castZ K 11) (K.mul be be)))) := by rw [eX]; lib_ring
      _ = _ := by lib_ring
  · rw [eU, eV]
    calc s = K.neg (K.mul s (K.add (K.mul al al) (K.mul (castZ K 11) (K.mul be be)))) := by rw [eX]; lib_ring
      _ = _ := by lib_ring

end Split11p

#print axioms Split11p.y11
#print axioms Split11p.y12
#print axioms Split11p.y21
#print axioms Split11p.y22
#print axioms Split11p.det_Y
#print axioms Split11p.det_norm
#print axioms Split11p.coords
