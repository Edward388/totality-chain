/-
  ym/R2aDiff — T45, G56e-4b5 [T1] (R2a-1): the eighth difference of g_e = P(e)·w^e·q^{e²} at i,
      shift   g_{i+r} = w^i q^{i²}·P(i+r)·ρ_i^r·q^{r²},     ρ_i = w·q^{2i}
      d8      Δ⁸g_i = w^i q^{i²}·D8(i),   D8(i) = Σ_{r ≤ 8} (−1)^{8−r} C(8,r)·P(i+r)·ρ_i^r·q^{r²}
  Lean 4 core only, no axioms.
-/
import ym.Dlt8
import ym.ZUp
import ym.PHead

namespace R2aDiff

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- g_e = P(e)·w^e·q^{e²} -/
def gq (P : Nat → R) (w q : R) (e : Nat) : R := K.mul (P e) (K.mul (pwR K w e) (pwR K q (e * e)))

/-- D8(i) -/
def D8 (P : Nat → R) (w q : R) (i : Nat) : R :=
  (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (cN K 1) (K.mul (P (i + 0)) (K.mul (pwR K (K.mul w (pwR K q (2 * i))) 0) (pwR K q (0 * 0))))) (K.mul (K.neg (cN K 8)) (K.mul (P (i + 1)) (K.mul (pwR K (K.mul w (pwR K q (2 * i))) 1) (pwR K q (1 * 1)))))) (K.mul (cN K 28) (K.mul (P (i + 2)) (K.mul (pwR K (K.mul w (pwR K q (2 * i))) 2) (pwR K q (2 * 2)))))) (K.mul (K.neg (cN K 56)) (K.mul (P (i + 3)) (K.mul (pwR K (K.mul w (pwR K q (2 * i))) 3) (pwR K q (3 * 3)))))) (K.mul (cN K 70) (K.mul (P (i + 4)) (K.mul (pwR K (K.mul w (pwR K q (2 * i))) 4) (pwR K q (4 * 4)))))) (K.mul (K.neg (cN K 56)) (K.mul (P (i + 5)) (K.mul (pwR K (K.mul w (pwR K q (2 * i))) 5) (pwR K q (5 * 5)))))) (K.mul (cN K 28) (K.mul (P (i + 6)) (K.mul (pwR K (K.mul w (pwR K q (2 * i))) 6) (pwR K q (6 * 6)))))) (K.mul (K.neg (cN K 8)) (K.mul (P (i + 7)) (K.mul (pwR K (K.mul w (pwR K q (2 * i))) 7) (pwR K q (7 * 7)))))) (K.mul (cN K 1) (K.mul (P (i + 8)) (K.mul (pwR K (K.mul w (pwR K q (2 * i))) 8) (pwR K q (8 * 8))))))

theorem shift (P : Nat → R) (w q : R) (i r : Nat) :
    gq K P w q (i + r) = K.mul (K.mul (pwR K w i) (pwR K q (i * i)))
      (K.mul (P (i + r)) (K.mul (pwR K (K.mul w (pwR K q (2 * i))) r) (pwR K q (r * r)))) := by
  unfold gq
  have ex : (i + r) * (i + r) = i * i + ((2 * i) * r + r * r) := by lib_nat
  rw [ex, GKS.pwR_add K w i r, GKS.pwR_add K q (i * i), GKS.pwR_add K q ((2 * i) * r), PHead.pw_mul K q (2 * i) r,
    ZUp.pw_mul2 K w (pwR K q (2 * i)) r]
  generalize pwR K w i = a
  generalize pwR K w r = b
  generalize pwR K q (i * i) = c
  generalize pwR K (pwR K q (2 * i)) r = d
  generalize pwR K q (r * r) = e
  generalize P (i + r) = p
  lib_ring

theorem d8 (P : Nat → R) (w q : R) (i : Nat) :
    BooleAlt.dltK K (gq K P w q) 8 i = K.mul (K.mul (pwR K w i) (pwR K q (i * i))) (D8 K P w q i) := by
  have h0 : gq K P w q (i) = _ := shift K P w q i 0
  have h1 : gq K P w q (i + 1) = _ := shift K P w q i 1
  have h2 : gq K P w q (i + 1 + 1) = _ := shift K P w q i 2
  have h3 : gq K P w q (i + 1 + 1 + 1) = _ := shift K P w q i 3
  have h4 : gq K P w q (i + 1 + 1 + 1 + 1) = _ := shift K P w q i 4
  have h5 : gq K P w q (i + 1 + 1 + 1 + 1 + 1) = _ := shift K P w q i 5
  have h6 : gq K P w q (i + 1 + 1 + 1 + 1 + 1 + 1) = _ := shift K P w q i 6
  have h7 : gq K P w q (i + 1 + 1 + 1 + 1 + 1 + 1 + 1) = _ := shift K P w q i 7
  have h8 : gq K P w q (i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = _ := shift K P w q i 8
  rw [Dlt8.dlt8, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  unfold D8
  generalize pwR K w i = a
  generalize pwR K q (i * i) = c
  generalize P (i + 0) = p0
  generalize pwR K (K.mul w (pwR K q (2 * i))) 0 = z0
  generalize pwR K q (0 * 0) = e0
  generalize P (i + 1) = p1
  generalize pwR K (K.mul w (pwR K q (2 * i))) 1 = z1
  generalize pwR K q (1 * 1) = e1
  generalize P (i + 2) = p2
  generalize pwR K (K.mul w (pwR K q (2 * i))) 2 = z2
  generalize pwR K q (2 * 2) = e2
  generalize P (i + 3) = p3
  generalize pwR K (K.mul w (pwR K q (2 * i))) 3 = z3
  generalize pwR K q (3 * 3) = e3
  generalize P (i + 4) = p4
  generalize pwR K (K.mul w (pwR K q (2 * i))) 4 = z4
  generalize pwR K q (4 * 4) = e4
  generalize P (i + 5) = p5
  generalize pwR K (K.mul w (pwR K q (2 * i))) 5 = z5
  generalize pwR K q (5 * 5) = e5
  generalize P (i + 6) = p6
  generalize pwR K (K.mul w (pwR K q (2 * i))) 6 = z6
  generalize pwR K q (6 * 6) = e6
  generalize P (i + 7) = p7
  generalize pwR K (K.mul w (pwR K q (2 * i))) 7 = z7
  generalize pwR K q (7 * 7) = e7
  generalize P (i + 8) = p8
  generalize pwR K (K.mul w (pwR K q (2 * i))) 8 = z8
  generalize pwR K q (8 * 8) = e8
  unfold SU2Char.cN
  ring_z

end R2aDiff

#print axioms R2aDiff.shift
#print axioms R2aDiff.d8
