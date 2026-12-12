/-
  ym/A1C — T45, G50 step 2: the first bond-moving coefficients of c = X·X in autocorrelations.
  With x = co X (length M+1 = L) and R_k = Σ_i x_i x_{i+k}:
    c₁ = 2R₁,  c₂ = 2R₂ + R₀ − x₀²,  c₃ = 2R₃ + 2R₁ − 2x₀x₁,
  via the reflected CG rows Ψ(j,t) (CgWindow.Psi_lo/hi) and A1Ip. Lean 4 core only, no axioms.
-/
import ym.A1Ip

namespace A1C

open YMChain QBinom CgWindow HeatPair A1Ip MigdalCone

variable {R : Type} (K : DetChain.CRing R)

theorem psi2 (X : List R) : ∀ j, Psi K X j 2 = p2v K (co K X) j
  | 0 => by
    have := Psi_lo K X 0 2; rw [Nat.zero_add] at this; rw [this]
    show K.add K.zero (co K X (2 + 2 * 0)) = co K X 2; rw [show 2 + 2 * 0 = 2 from rfl]; lib_ring
  | 1 => by
    have := Psi_lo K X 1 1; rw [show 1 + 1 = 2 from rfl] at this; rw [this]
    show K.add (K.add K.zero (co K X (1 + 2 * 0))) (co K X (1 + 2 * 1)) = K.add (K.add K.zero (co K X 1)) (co K X 3)
    rfl
  | d + 2 => by
    have := Psi_hi K X 2 d; rw [show 2 + d = d + 2 by lib_nat] at this; rw [this]
    show K.add (K.add (K.add K.zero (co K X (d + 2 * 0))) (co K X (d + 2 * 1))) (co K X (d + 2 * 2))
      = K.add (K.add (co K X d) (co K X (d + 1 + 1))) (co K X (d + 1 + 3))
    rw [show d + 2 * 0 = d by lib_nat, show d + 2 * 1 = d + 1 + 1 by lib_nat, show d + 2 * 2 = d + 1 + 3 by lib_nat]; lib_ring

/-- the reflected row of width 3 -/
def p3v (x : Nat → R) : Nat → R
  | 0 => x 3
  | 1 => K.add (x 2) (x 4)
  | 2 => K.add (K.add (x 1) (x 3)) (x 5)
  | d + 3 => K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6))

theorem psi3 (X : List R) : ∀ j, Psi K X j 3 = p3v K (co K X) j
  | 0 => by
    have := Psi_lo K X 0 3; rw [Nat.zero_add] at this; rw [this]
    show K.add K.zero (co K X (3 + 2 * 0)) = co K X 3; rw [show 3 + 2 * 0 = 3 from rfl]; lib_ring
  | 1 => by
    have := Psi_lo K X 1 2; rw [show 1 + 2 = 3 from rfl] at this; rw [this]
    show K.add (K.add K.zero (co K X (2 + 2 * 0))) (co K X (2 + 2 * 1)) = K.add (co K X 2) (co K X 4)
    rw [show 2 + 2 * 0 = 2 from rfl, show 2 + 2 * 1 = 4 from rfl]; lib_ring
  | 2 => by
    have := Psi_lo K X 2 1; rw [show 2 + 1 = 3 from rfl] at this; rw [this]
    show K.add (K.add (K.add K.zero (co K X (1 + 2 * 0))) (co K X (1 + 2 * 1))) (co K X (1 + 2 * 2))
      = K.add (K.add (co K X 1) (co K X 3)) (co K X 5)
    rw [show 1 + 2 * 0 = 1 from rfl, show 1 + 2 * 1 = 3 from rfl, show 1 + 2 * 2 = 5 from rfl]; lib_ring
  | d + 3 => by
    have := Psi_hi K X 3 d; rw [show 3 + d = d + 3 by lib_nat] at this; rw [this]
    show K.add (K.add (K.add (K.add K.zero (co K X (d + 2 * 0))) (co K X (d + 2 * 1))) (co K X (d + 2 * 2))) (co K X (d + 2 * 3))
      = K.add (K.add (K.add (co K X d) (co K X (d + 2))) (co K X (d + 4))) (co K X (d + 6))
    rw [show d + 2 * 0 = d by lib_nat, show d + 2 * 1 = d + 2 by lib_nat, show d + 2 * 2 = d + 4 by lib_nat,
      show d + 2 * 3 = d + 6 by lib_nat]; lib_ring

section ceq

variable (x : Nat → R) (L : Nat) (hz : ∀ t, L ≤ t → x t = K.zero)

include hz in
theorem R3sh (k m : Nat) : ip K (fun i => x (i + 3)) (fun i => x (i + 3 + k)) (L + m)
    = K.add (Rk K x L k) (K.add (K.add (K.neg (K.mul (x 0) (x k))) (K.neg (K.mul (x 1) (x (1 + k))))) (K.neg (K.mul (x 2) (x (2 + k))))) := by
  have h := ip_head K (fun i => x (i + 2)) (fun i => x (i + 2 + k)) (L + m)
  rw [show L + m + 1 = L + (m + 1) from rfl, R2sh K x L hz] at h
  have h' : K.add (Rk K x L k) (K.add (K.neg (K.mul (x 0) (x k))) (K.neg (K.mul (x 1) (x (1 + k)))))
      = K.add (K.mul (x 2) (x (2 + k))) (ip K (fun i => x (i + 3)) (fun i => x (i + 3 + k)) (L + m)) := by
    rw [h]
  rw [show ip K (fun i => x (i + 3)) (fun i => x (i + 3 + k)) (L + m)
      = K.add (K.add (Rk K x L k) (K.add (K.neg (K.mul (x 0) (x k))) (K.neg (K.mul (x 1) (x (1 + k)))))) (K.neg (K.mul (x 2) (x (2 + k)))) by
        rw [h']; lib_ring]
  lib_ring

include hz in
theorem ip_p3 : ip K x (p3v K x) (L + 4)
    = K.add (K.add (Rk K x L 3) (Rk K x L 3)) (K.add (K.add (Rk K x L 1) (Rk K x L 1)) (K.neg (K.add (K.mul (x 0) (x 1)) (K.mul (x 0) (x 1))))) := by
  show ip K x (p3v K x) (L + 1 + 1 + 1 + 1) = _
  rw [ip_head, ip_head, ip_head]
  rw [ip_ext K (fun i => x (i + 1 + 1 + 1)) (fun i => x (i + 3)) (fun i => p3v K x (i + 1 + 1 + 1))
      (fun d => K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6))) (fun i => rfl) (fun i => rfl),
    ip_add_r, ip_add_r, ip_add_r]
  have a : ip K (fun i => x (i + 3)) x (L + 1) = Rk K x L 3 := by rw [ip_comm]; exact Rtail K x L hz 3 1
  have b : ip K (fun i => x (i + 3)) (fun i => x (i + 2)) (L + 1)
      = K.add (Rk K x L 1) (K.add (K.neg (K.mul (x 0) (x 1))) (K.neg (K.mul (x 1) (x 2)))) := by
    rw [ip_comm]; exact R2sh K x L hz 1 1
  have c : ip K (fun i => x (i + 3)) (fun i => x (i + 4)) (L + 1)
      = K.add (Rk K x L 1) (K.add (K.add (K.neg (K.mul (x 0) (x 1))) (K.neg (K.mul (x 1) (x 2)))) (K.neg (K.mul (x 2) (x 3)))) :=
    R3sh K x L hz 1 1
  have d : ip K (fun i => x (i + 3)) (fun i => x (i + 6)) (L + 1)
      = K.add (Rk K x L 3) (K.add (K.add (K.neg (K.mul (x 0) (x 3))) (K.neg (K.mul (x 1) (x 4)))) (K.neg (K.mul (x 2) (x 5)))) :=
    R3sh K x L hz 3 1
  rw [a, b, c, d]
  show K.add (K.mul (x 0) (x 3)) (K.add (K.mul (x 1) (K.add (x 2) (x 4))) (K.add (K.mul (x 2) (K.add (K.add (x 1) (x 3)) (x 5))) _)) = _
  lib_ring

end ceq

theorem hzX (X : List R) (M : Nat) (hX : X.length = M + 1) : ∀ t, M + 1 ≤ t → co K X t = K.zero :=
  fun t ht => HeatLR.co_out K X t (by rw [hX]; exact ht)

theorem cgc_ip (X : List R) (M t : Nat) (hX : X.length = M + 1) (v : Nat → R) (hv : ∀ j, Psi K X j t = v j) (d : Nat) :
    cgc K X X t = ip K (co K X) v (M + 1 + d) := by
  rw [OneStep.cgc_sum K X X M t hX, ip_tail K _ _ (M + 1) (fun i hi => by rw [hzX K X M hX i hi]; lib_ring) d]
  exact sumN_ext K _ _ (fun j => by rw [hv]) _

theorem c1eq (X : List R) (M : Nat) (hX : X.length = M + 1) :
    cgc K X X 1 = K.add (Rk K (co K X) (M + 1) 1) (Rk K (co K X) (M + 1) 1) := by
  rw [cgc_ip K X M 1 hX (c1v K (co K X)) (fun j => by
    rw [LC0.psi1]; cases j with
    | zero => show co K X 1 = K.add K.zero (co K X 1); lib_ring
    | succ j => rfl) 3]
  have e := e9 K (co K X) (M + 1) (hzX K X M hX)
  rw [show M + 1 + 4 = M + 1 + 3 + 1 from rfl, ip_zz] at e
  exact e

theorem c2eq (X : List R) (M : Nat) (hX : X.length = M + 1) :
    cgc K X X 2 = K.add (K.add (Rk K (co K X) (M + 1) 2) (Rk K (co K X) (M + 1) 2))
      (K.add (Rk K (co K X) (M + 1) 0) (K.neg (K.mul (co K X 0) (co K X 0)))) := by
  rw [cgc_ip K X M 2 hX (p2v K (co K X)) (psi2 K X) 3]
  have e := e11 K (co K X) (M + 1) (hzX K X M hX)
  rw [show M + 1 + 4 = M + 1 + 3 + 1 from rfl, ip_zz] at e
  exact e

theorem c3eq (X : List R) (M : Nat) (hX : X.length = M + 1) :
    cgc K X X 3 = K.add (K.add (Rk K (co K X) (M + 1) 3) (Rk K (co K X) (M + 1) 3))
      (K.add (K.add (Rk K (co K X) (M + 1) 1) (Rk K (co K X) (M + 1) 1))
        (K.neg (K.add (K.mul (co K X 0) (co K X 1)) (K.mul (co K X 0) (co K X 1))))) := by
  rw [cgc_ip K X M 3 hX (p3v K (co K X)) (psi3 K X) 4]
  exact ip_p3 K (co K X) (M + 1) (hzX K X M hX)

end A1C

#print axioms A1C.psi2
#print axioms A1C.psi3
#print axioms A1C.R3sh
#print axioms A1C.ip_p3
#print axioms A1C.hzX
#print axioms A1C.cgc_ip
#print axioms A1C.c1eq
#print axioms A1C.c2eq
#print axioms A1C.c3eq
