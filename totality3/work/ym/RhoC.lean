/-
  ym/RhoC — T45, G69b3b: the CG coefficients step by the reflected correlation.
  Pointwise:  cg(j,k,n+2) + [j+k = n] = cg(j,k,n) + [|j-k| = n+2]   (from CgSplit.cg_split and lp_split),
  hence for every list X
    c_{n+2}(X) + s_n(X) = c_n(X) + d_{n+2}(X),
  s_n = sum_{j+k=n} x_j x_k (convolution), d_m = sum_{|j-k|=m} x_j x_k (= 2 r_m).
  With the odd reflection x~_{-k-2} = -x_k the right side difference d_{n+2} - s_n is the reflected
  correlation rho(n+2), so c_n = (1/2) sum_{|m| <= n, m = n mod 2} rho(m). Lean 4 core only, no axioms.
-/
import ym.RhoCD
import ym.CgSplit

namespace RhoC

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit

variable {R : Type} (K : DetChain.CRing R)

/-- the bilinear sum sum_{j,k} w(j,k) x_j x_k -/
def bil (X : List R) (w : Nat → Nat → Nat) : R := dot K 0 X (fun j => dot K 0 X (fun k => cN K (w j k)))

theorem cgc_bil (X : List R) (n : Nat) : cgc K X X n = bil K X (fun j k => cg j k n) := rfl

theorem lin (a c e f g h d : Nat) (h1 : c + d = e + f) (h2 : a + g = f) (h3 : d = h + g) : a + e = c + h := by
  have s : a + e + g = c + h + g := by
    calc a + e + g = e + (a + g) := by lib_nat
      _ = e + f := by rw [h2]
      _ = c + d := h1.symm
      _ = c + (h + g) := by rw [h3]
      _ = c + h + g := by lib_nat
  exact L1Full.cancel_add_r g _ _ s

/-- **pointwise step**: cg(j,k,n+2) + [j+k = n] = cg(j,k,n) + [|j-k| = n+2] -/
theorem cg_step (j k n : Nat) : cg j k (n + 2) + dl n (j + k) = cg j k n + dl (n + 2) (dist j k) := by
  have s0 := cg_split j k n
  have s2 := cg_split j k (n + 2)
  have p0 := lp_split n (j + k)
  have p2 := lp_split (n + 2) (dist j k)
  rw [p0] at s0
  exact lin (cg j k (n + 2)) (cg j k n) (dl n (j + k)) (lp (n + 2) (j + k)) (lp (n + 2 + 2) (dist j k))
    (dl (n + 2) (dist j k)) (lp (n + 2) (dist j k)) s0 s2 p2

theorem bil_add (X : List R) (v w : Nat → Nat → Nat) :
    K.add (bil K X v) (bil K X w) = bil K X (fun j k => v j k + w j k) := by
  unfold bil
  rw [← dot_fadd K]
  apply dot_ext K
  intro j
  dsimp only
  rw [← dot_fadd K]
  apply dot_ext K
  intro k
  exact (cN_add K (v j k) (w j k)).symm

/-- **c_{n+2} + s_n = c_n + d_{n+2}** -/
theorem cgc_step (X : List R) (n : Nat) :
    K.add (cgc K X X (n + 2)) (bil K X (fun j k => dl n (j + k)))
      = K.add (cgc K X X n) (bil K X (fun j k => dl (n + 2) (dist j k))) := by
  rw [cgc_bil, cgc_bil, bil_add, bil_add]
  unfold bil
  apply dot_ext K
  intro j
  apply dot_ext K
  intro k
  dsimp only
  rw [cg_step j k n]

end RhoC

#print axioms RhoC.lin
#print axioms RhoC.cg_step
#print axioms RhoC.bil_add
#print axioms RhoC.cgc_step
