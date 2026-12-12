/-
  lib/Gauge2DFin.lean — T46 shared library (G876–G879): exact solution of 2D finite gauge group on a disk.

  In the setting of LibHeatGroup (H(c) = Σ_r d_r c_r χ_r, d_s(χ_r*χ_s) = |G|δ_rs χ_s), the disk glued from n+1 plaquettes:
    P 0 = H(c), P (n+1) = P n * H(c)
    disk_pow        P n = |G|ⁿ·H(c^{n+1})
    disk_Z          if χ_r(1) = d_r then H(c)(1) = Σ_r d_r c_r d_r         (partition function Σ d_r² c_r)
    disk_wilson     Σ_g P n (g) χ_s(g⁻¹) = |G|ⁿ·(|G|·d_s c_s^{n+1})    (χ_s loop on the boundary)
    area_law        |G|·d_s c_s^{n+1}·P n (1) = Z_{n+1}·Σ_g P n (g) χ_s(g⁻¹)   (division-free form of ⟨W_s⟩ = d_s c_s^{n+1}/Σ_r d_r² c_r^{n+1})
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeatGroup

namespace LibGauge2DFin
open LibSum LibSemi LibGS LibLegSum LibRepOps LibGroupConv LibHeatGroup

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G)
  {J : Type} [DecidableEq J] (lr : List J) (hlr : ∀ s, s ∈ lr → OneHotK K lr s)
  (χ : J → G → R) (d : J → R)
  (cc : ∀ s, s ∈ lr → ∀ r x, K.mul (d s) (conv K Gp els (χ r) (χ s) x)
      = K.mul (indK K (decide (r = s))) (K.mul (sum K (fun _ => K.one) els) (χ s x)))

/-- c^{n+1}. -/
def cp (c : J → R) : Nat → J → R
  | 0 => c
  | n + 1 => fun r => K.mul (cp c n r) (c r)

/-- |G|ⁿ. -/
def gp : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (gp n) (sum K (fun _ => K.one) els)

/-- Disk weight with n+1 plaquettes. -/
def P (c : J → R) : Nat → G → R
  | 0 => H K lr χ d c
  | n + 1 => fun x => conv K Gp els (P c n) (H K lr χ d c) x

include hlr cc in
/-- **Disk = power of the heat kernel.** -/
theorem disk_pow (c : J → R) : ∀ n x, P K Gp els lr χ d c n x = K.mul (gp K els n) (H K lr χ d (cp K c n) x)
  | 0, x => (K.one_mul _).symm
  | n + 1, x => by
    show conv K Gp els (P K Gp els lr χ d c n) (H K lr χ d c) x = _
    rw [conv_congr_left K Gp els _ _ _ (disk_pow c n), conv_smul_left,
      heat_semigroup K Gp els lr hlr χ d cc (cp K c n) c, ← K.mul_assoc]
    rfl

omit [DecidableEq J] in
/-- **Partition function.** If χ_r(1) = d_r then H(c)(1) = Σ_r d_r c_r d_r. -/
theorem disk_Z (h1 : ∀ r, χ r Gp.one = d r) (c : J → R) :
    H K lr χ d c Gp.one = sum K (fun r => K.mul (K.mul (d r) (c r)) (d r)) lr :=
  sum_ext K _ _ (fun r => by rw [h1]) lr

include hlr cc in
/-- **Wilson loop.** -/
theorem disk_wilson (orth : ∀ r s, sum K (fun g => K.mul (χ r g) (χ s (Gp.inv g))) els
      = K.mul (sum K (fun _ => K.one) els) (indK K (decide (r = s))))
    (c : J → R) (n : Nat) (s : J) (hs : s ∈ lr) :
    sum K (fun g => K.mul (P K Gp els lr χ d c n g) (χ s (Gp.inv g))) els
      = K.mul (gp K els n) (K.mul (sum K (fun _ => K.one) els) (K.mul (d s) (cp K c n s))) := by
  rw [sum_ext K _ _ (fun g => by rw [disk_pow K Gp els lr hlr χ d cc c n g, K.mul_assoc]) els, ← mul_sum]
  exact congrArg (K.mul (gp K els n))
    (coeff_extract K Gp els lr χ orth (fun r => K.mul (d r) (cp K c n r)) s (hlr s hs))

include hlr cc in
/-- **2D area law** (division-free form). -/
theorem area_law (orth : ∀ r s, sum K (fun g => K.mul (χ r g) (χ s (Gp.inv g))) els
      = K.mul (sum K (fun _ => K.one) els) (indK K (decide (r = s))))
    (h1 : ∀ r, χ r Gp.one = d r) (c : J → R) (n : Nat) (s : J) (hs : s ∈ lr) :
    K.mul (K.mul (sum K (fun _ => K.one) els) (K.mul (d s) (cp K c n s))) (P K Gp els lr χ d c n Gp.one)
      = K.mul (sum K (fun r => K.mul (K.mul (d r) (cp K c n r)) (d r)) lr)
          (sum K (fun g => K.mul (P K Gp els lr χ d c n g) (χ s (Gp.inv g))) els) := by
  rw [disk_wilson K Gp els lr hlr χ d cc orth c n s hs, disk_pow K Gp els lr hlr χ d cc c n,
    disk_Z K Gp lr χ d h1]
  generalize K.mul (sum K (fun _ => K.one) els) (K.mul (d s) (cp K c n s)) = A
  generalize sum K (fun r => K.mul (K.mul (d r) (cp K c n r)) (d r)) lr = Z
  rw [← K.mul_assoc, K.mul_comm A, K.mul_assoc, ← K.mul_assoc Z, K.mul_comm Z, K.mul_assoc, K.mul_comm A Z]

end LibGauge2DFin

#print axioms LibGauge2DFin.disk_pow
#print axioms LibGauge2DFin.disk_Z
#print axioms LibGauge2DFin.disk_wilson
#print axioms LibGauge2DFin.area_law
