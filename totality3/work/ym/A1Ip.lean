/-
  ym/A1Ip — T45, G50 (A) at n = 1, step 1: inner products of shifted vectors as autocorrelations.
  For x : ℕ → R vanishing from L on, with R_k = Σ_{i<L+4} x_i x_{i+k}, the inner products over [0, L+4) of the
  vectors S⁻ᵃx (CgWindow.Zs), χ₁x = Zs x + x(·+1) and ψ₂x (the reflected CG row of width 2) reduce to R_0..R_3, x_0, x_1.
  Lean 4 core only, no axioms.
-/
import ym.LC0

namespace A1Ip

open YMChain QBinom CgWindow

variable {R : Type} (K : DetChain.CRing R)

def ip (f g : Nat → R) (N : Nat) : R := sumN K (fun i => K.mul (f i) (g i)) N

theorem ip_zz (f g : Nat → R) (n : Nat) : ip K (Zs K f) (Zs K g) (n + 1) = ip K f g n := by
  unfold ip; rw [sumN_shift]; show K.add (K.mul K.zero K.zero) _ = _; rw [show K.mul K.zero K.zero = K.zero by lib_ring, K.zero_add]; rfl

theorem ip_z1 (f g : Nat → R) (n : Nat) : ip K (Zs K f) g (n + 1) = ip K f (fun i => g (i + 1)) n := by
  unfold ip; rw [sumN_shift]; show K.add (K.mul K.zero (g 0)) _ = _; rw [show K.mul K.zero (g 0) = K.zero by lib_ring, K.zero_add]; rfl

theorem ip_1z (f g : Nat → R) (n : Nat) : ip K f (Zs K g) (n + 1) = ip K (fun i => f (i + 1)) g n := by
  unfold ip; rw [sumN_shift]; show K.add (K.mul (f 0) K.zero) _ = _; rw [show K.mul (f 0) K.zero = K.zero by lib_ring, K.zero_add]; rfl

theorem ip_head (f g : Nat → R) (n : Nat) : ip K f g (n + 1) = K.add (K.mul (f 0) (g 0)) (ip K (fun i => f (i + 1)) (fun i => g (i + 1)) n) := by
  unfold ip; rw [sumN_shift]

theorem ip_add_l (f f' g : Nat → R) (n : Nat) : ip K (fun i => K.add (f i) (f' i)) g n = K.add (ip K f g n) (ip K f' g n) := by
  unfold ip
  rw [sumN_ext K _ (fun i => K.add (K.mul (f i) (g i)) (K.mul (f' i) (g i)))
    (fun i => by show K.mul (K.add (f i) (f' i)) (g i) = K.add (K.mul (f i) (g i)) (K.mul (f' i) (g i)); lib_ring) n, sumN_add]

theorem ip_add_r (f g g' : Nat → R) (n : Nat) : ip K f (fun i => K.add (g i) (g' i)) n = K.add (ip K f g n) (ip K f g' n) := by
  unfold ip
  rw [sumN_ext K _ (fun i => K.add (K.mul (f i) (g i)) (K.mul (f i) (g' i)))
    (fun i => by show K.mul (f i) (K.add (g i) (g' i)) = K.add (K.mul (f i) (g i)) (K.mul (f i) (g' i)); lib_ring) n, sumN_add]

theorem ip_comm (f g : Nat → R) (n : Nat) : ip K f g n = ip K g f n := by
  unfold ip; exact sumN_ext K _ _ (fun i => by lib_ring) n

theorem ip_ext (f f' g g' : Nat → R) (hf : ∀ i, f i = f' i) (hg : ∀ i, g i = g' i) (n : Nat) : ip K f g n = ip K f' g' n := by
  unfold ip; exact sumN_ext K _ _ (fun i => by rw [hf, hg]) n

/-- a sum whose terms vanish from n on does not change when extended -/
theorem ip_tail (f g : Nat → R) (n : Nat) (h : ∀ i, n ≤ i → K.mul (f i) (g i) = K.zero) (d : Nat) : ip K f g (n + d) = ip K f g n := by
  unfold ip; exact LC0.sum_zero_tail K _ n h d

section closed

variable (x : Nat → R) (L : Nat) (hz : ∀ t, L ≤ t → x t = K.zero)

/-- autocorrelation R_k = Σ_{i<L} x_i x_{i+k} -/
def Rk (k : Nat) : R := ip K x (fun i => x (i + k)) L

include hz in
theorem Rtail (k m : Nat) : ip K x (fun i => x (i + k)) (L + m) = Rk K x L k :=
  ip_tail K _ _ L (fun i hi => by show K.mul (x i) (x (i + k)) = K.zero; rw [hz i hi]; lib_ring) m

include hz in
theorem R1sh (k m : Nat) : ip K (fun i => x (i + 1)) (fun i => x (i + 1 + k)) (L + m)
    = K.add (Rk K x L k) (K.neg (K.mul (x 0) (x k))) := by
  have h := ip_head K x (fun i => x (i + k)) (L + m)
  rw [show L + m + 1 = L + (m + 1) from rfl, Rtail K x L hz] at h
  rw [h, Nat.zero_add]
  lib_ring

def c1v : Nat → R := fun i => K.add (Zs K x i) (x (i + 1))
def p2v : Nat → R
  | 0 => x 2
  | i + 1 => K.add (K.add (Zs K x i) (x (i + 1))) (x (i + 3))

include hz in
theorem e1 : ip K (Zs K (Zs K (Zs K x))) (Zs K x) (L + 4) = Rk K x L 2 := by
  show ip K (Zs K (Zs K (Zs K x))) (Zs K x) (L + 3 + 1) = _
  rw [ip_zz]; show ip K (Zs K (Zs K x)) x (L + 2 + 1) = _
  rw [ip_z1]; show ip K (Zs K x) (fun i => x (i + 1)) (L + 1 + 1) = _
  rw [ip_z1]; exact Rtail K x L hz 2 1

include hz in
theorem e2 : ip K (Zs K (Zs K x)) x (L + 4) = Rk K x L 2 := by
  show ip K (Zs K (Zs K x)) x (L + 3 + 1) = _
  rw [ip_z1]; show ip K (Zs K x) (fun i => x (i + 1)) (L + 2 + 1) = _
  rw [ip_z1]; exact Rtail K x L hz 2 2

include hz in
theorem e3 : ip K (Zs K (Zs K (Zs K x))) x (L + 4) = Rk K x L 3 := by
  show ip K (Zs K (Zs K (Zs K x))) x (L + 3 + 1) = _
  rw [ip_z1]; show ip K (Zs K (Zs K x)) (fun i => x (i + 1)) (L + 2 + 1) = _
  rw [ip_z1]; show ip K (Zs K x) (fun i => x (i + 2)) (L + 1 + 1) = _
  rw [ip_z1]; exact Rtail K x L hz 3 1

include hz in
theorem e4 : ip K (Zs K (Zs K x)) (Zs K x) (L + 4) = Rk K x L 1 := by
  show ip K (Zs K (Zs K x)) (Zs K x) (L + 3 + 1) = _
  rw [ip_zz]; show ip K (Zs K x) x (L + 2 + 1) = _
  rw [ip_z1]; exact Rtail K x L hz 1 2

include hz in
theorem e5 : ip K (Zs K (c1v K x)) x (L + 4)
    = K.add (Rk K x L 2) (K.add (Rk K x L 0) (K.neg (K.mul (x 0) (x 0)))) := by
  show ip K (Zs K (c1v K x)) x (L + 3 + 1) = _
  rw [ip_z1]; unfold c1v
  rw [ip_add_l]
  have a : ip K (Zs K x) (fun i => x (i + 1)) (L + 3) = Rk K x L 2 := by
    show ip K (Zs K x) (fun i => x (i + 1)) (L + 2 + 1) = _; rw [ip_z1]; exact Rtail K x L hz 2 2
  have b := R1sh K x L hz 0 3
  rw [a, show ip K (fun i => x (i + 1)) (fun i => x (i + 1)) (L + 3) = ip K (fun i => x (i + 1)) (fun i => x (i + 1 + 0)) (L + 3) from rfl, b]

include hz in
theorem e6 : ip K (Zs K (c1v K x)) (Zs K x) (L + 4) = K.add (Rk K x L 1) (Rk K x L 1) := by
  show ip K (Zs K (c1v K x)) (Zs K x) (L + 3 + 1) = _
  rw [ip_zz]; unfold c1v; rw [ip_add_l]
  have a : ip K (Zs K x) x (L + 3) = Rk K x L 1 := by
    show ip K (Zs K x) x (L + 2 + 1) = _; rw [ip_z1]; exact Rtail K x L hz 1 2
  have b : ip K (fun i => x (i + 1)) x (L + 3) = Rk K x L 1 := by
    rw [ip_comm]; exact Rtail K x L hz 1 3
  rw [a, b]

include hz in
theorem R2sh (k m : Nat) : ip K (fun i => x (i + 2)) (fun i => x (i + 2 + k)) (L + m)
    = K.add (Rk K x L k) (K.add (K.neg (K.mul (x 0) (x k))) (K.neg (K.mul (x 1) (x (1 + k))))) := by
  have h := ip_head K (fun i => x (i + 1)) (fun i => x (i + 1 + k)) (L + m)
  rw [show L + m + 1 = L + (m + 1) from rfl, R1sh K x L hz] at h
  have h' : K.add (Rk K x L k) (K.neg (K.mul (x 0) (x k)))
      = K.add (K.mul (x 1) (x (1 + k))) (ip K (fun i => x (i + 2)) (fun i => x (i + 2 + k)) (L + m)) := by
    rw [h]
  rw [show ip K (fun i => x (i + 2)) (fun i => x (i + 2 + k)) (L + m)
      = K.add (K.add (Rk K x L k) (K.neg (K.mul (x 0) (x k)))) (K.neg (K.mul (x 1) (x (1 + k)))) by rw [h']; lib_ring]
  lib_ring

include hz in
theorem e7 : ip K (Zs K (Zs K (c1v K x))) x (L + 4)
    = K.add (Rk K x L 3) (K.add (Rk K x L 1) (K.neg (K.mul (x 0) (x 1)))) := by
  show ip K (Zs K (Zs K (c1v K x))) x (L + 3 + 1) = _
  rw [ip_z1]; show ip K (Zs K (c1v K x)) (fun i => x (i + 1)) (L + 2 + 1) = _
  rw [ip_z1]; unfold c1v; rw [ip_add_l]
  have a : ip K (Zs K x) (fun i => x (i + 1 + 1)) (L + 2) = Rk K x L 3 := by
    show ip K (Zs K x) (fun i => x (i + 1 + 1)) (L + 1 + 1) = _; rw [ip_z1]; exact Rtail K x L hz 3 1
  have b : ip K (fun i => x (i + 1)) (fun i => x (i + 1 + 1)) (L + 2) = K.add (Rk K x L 1) (K.neg (K.mul (x 0) (x 1))) :=
    R1sh K x L hz 1 2
  rw [a, b]

include hz in
theorem e8 : ip K (Zs K (Zs K (c1v K x))) (Zs K x) (L + 4)
    = K.add (Rk K x L 2) (K.add (Rk K x L 0) (K.neg (K.mul (x 0) (x 0)))) := by
  show ip K (Zs K (Zs K (c1v K x))) (Zs K x) (L + 3 + 1) = _
  rw [ip_zz]; show ip K (Zs K (c1v K x)) x (L + 2 + 1) = _
  rw [ip_z1]; unfold c1v; rw [ip_add_l]
  have a : ip K (Zs K x) (fun i => x (i + 1)) (L + 2) = Rk K x L 2 := by
    show ip K (Zs K x) (fun i => x (i + 1)) (L + 1 + 1) = _; rw [ip_z1]; exact Rtail K x L hz 2 1
  have b : ip K (fun i => x (i + 1)) (fun i => x (i + 1)) (L + 2) = K.add (Rk K x L 0) (K.neg (K.mul (x 0) (x 0))) :=
    R1sh K x L hz 0 2
  rw [a, b]

include hz in
theorem e9 : ip K (Zs K x) (Zs K (c1v K x)) (L + 4) = K.add (Rk K x L 1) (Rk K x L 1) := by
  show ip K (Zs K x) (Zs K (c1v K x)) (L + 3 + 1) = _
  rw [ip_zz]; unfold c1v; rw [ip_add_r]
  have a : ip K x (Zs K x) (L + 3) = Rk K x L 1 := by
    show ip K x (Zs K x) (L + 2 + 1) = _; rw [ip_1z, ip_comm]; exact Rtail K x L hz 1 2
  rw [a, Rtail K x L hz 1 3]

include hz in
theorem e10 : ip K x (Zs K (p2v K x)) (L + 4)
    = K.add (Rk K x L 3) (K.add (K.add (Rk K x L 1) (Rk K x L 1)) (K.neg (K.add (K.mul (x 0) (x 1)) (K.mul (x 0) (x 1))))) := by
  show ip K x (Zs K (p2v K x)) (L + 3 + 1) = _
  rw [ip_1z]; show ip K (fun i => x (i + 1)) (p2v K x) (L + 2 + 1) = _
  rw [ip_head, ip_ext K (fun i => x (i + 1 + 1)) (fun i => x (i + 2)) (fun i => p2v K x (i + 1)) (fun i => K.add (K.add (Zs K x i) (x (i + 1))) (x (i + 3))) (fun i => rfl) (fun i => rfl),
    ip_add_r, ip_add_r]
  have a : ip K (fun i => x (i + 2)) (Zs K x) (L + 2) = Rk K x L 3 := by
    show ip K (fun i => x (i + 2)) (Zs K x) (L + 1 + 1) = _; rw [ip_1z, ip_comm]; exact Rtail K x L hz 3 1
  have b : ip K (fun i => x (i + 2)) (fun i => x (i + 1)) (L + 2) = K.add (Rk K x L 1) (K.neg (K.mul (x 0) (x 1))) := by
    rw [ip_comm]; exact R1sh K x L hz 1 2
  have c : ip K (fun i => x (i + 2)) (fun i => x (i + 3)) (L + 2)
      = K.add (Rk K x L 1) (K.add (K.neg (K.mul (x 0) (x 1))) (K.neg (K.mul (x 1) (x 2)))) := R2sh K x L hz 1 2
  rw [a, b, c]
  show K.add (K.mul (x (0 + 1)) (x 2)) _ = _
  rw [Nat.zero_add]; lib_ring

include hz in
theorem e11 : ip K (Zs K x) (Zs K (p2v K x)) (L + 4)
    = K.add (K.add (Rk K x L 2) (Rk K x L 2)) (K.add (Rk K x L 0) (K.neg (K.mul (x 0) (x 0)))) := by
  show ip K (Zs K x) (Zs K (p2v K x)) (L + 3 + 1) = _
  rw [ip_zz]; show ip K x (p2v K x) (L + 2 + 1) = _
  rw [ip_head, ip_ext K (fun i => x (i + 1)) (fun i => x (i + 1)) (fun i => p2v K x (i + 1)) (fun i => K.add (K.add (Zs K x i) (x (i + 1))) (x (i + 3))) (fun i => rfl) (fun i => rfl),
    ip_add_r, ip_add_r]
  have a : ip K (fun i => x (i + 1)) (Zs K x) (L + 2) = Rk K x L 2 := by
    show ip K (fun i => x (i + 1)) (Zs K x) (L + 1 + 1) = _; rw [ip_1z, ip_comm]; exact Rtail K x L hz 2 1
  have b : ip K (fun i => x (i + 1)) (fun i => x (i + 1)) (L + 2) = K.add (Rk K x L 0) (K.neg (K.mul (x 0) (x 0))) :=
    R1sh K x L hz 0 2
  have c : ip K (fun i => x (i + 1)) (fun i => x (i + 3)) (L + 2) = K.add (Rk K x L 2) (K.neg (K.mul (x 0) (x 2))) :=
    R1sh K x L hz 2 2
  rw [a, b, c]
  show K.add (K.mul (x 0) (x 2)) _ = _
  lib_ring

end closed

end A1Ip

#print axioms A1Ip.ip_zz
#print axioms A1Ip.ip_z1
#print axioms A1Ip.ip_tail
#print axioms A1Ip.Rtail
#print axioms A1Ip.R1sh
#print axioms A1Ip.e1
#print axioms A1Ip.e5
#print axioms A1Ip.e6
#print axioms A1Ip.R2sh
#print axioms A1Ip.e7
#print axioms A1Ip.e8
#print axioms A1Ip.e9
#print axioms A1Ip.e10
#print axioms A1Ip.e11
#print axioms A1Ip.ip_1z
#print axioms A1Ip.ip_head
#print axioms A1Ip.ip_add_l
#print axioms A1Ip.ip_add_r
#print axioms A1Ip.ip_comm
#print axioms A1Ip.ip_ext
#print axioms A1Ip.e2
#print axioms A1Ip.e3
#print axioms A1Ip.e4
