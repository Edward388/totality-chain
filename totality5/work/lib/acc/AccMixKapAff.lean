/-
  lib/acc/AccMixKapAff.lean — T46 shared library, P vs NP cell 5' (round 808). **The coefficient kap is affine along
  blocks with weighted sum 0 mod 3.** For g of period 6, counts t with Nof t = M + 2 and blocks b, c (type counts)
  with Off b + 2 Nof b = 0 and Off c + 2 Nof c = 0 mod 3 (that is, weighted sum of the block = 0 mod 3):
  kap g (t + b + c) = kap g (t + b) xor kap g (t + c) xor kap g t (kap_aff). From AccMixAff.aff_f by reducing counts
  and offsets mod 6. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixAff
namespace LibAccMixKapAff
set_option autoImplicit false
open LibMod (md dv spec md_lt md_add_l md_add_r md_add_mul)
open LibAccMixDiff (Dpow Per6 Dpow_per)
open LibAccMixPow (Dpow_add)
open LibAccMixW (Wp Wp_pow)
open LibAccMixWin (Nof)
open LibAccMixRes (per_md pow_md)
open LibAccMixWindow (Off kap h6)
open LibAccMixAffTab (z3)
open LibAccMixAff (aff_f)

theorem h3 : 0 < 3 := Nat.succ_pos 2

theorem nof_add (t0 t1 t2 t3 b0 b1 b2 b3 : Nat) :
    Nof (t0 + b0) (t1 + b1) (t2 + b2) (t3 + b3) = Nof b0 b1 b2 b3 + Nof t0 t1 t2 t3 := by
  show t0 + b0 + (t3 + b3) + 2 * (t1 + b1 + (t2 + b2)) = b0 + b3 + 2 * (b1 + b2) + (t0 + t3 + 2 * (t1 + t2))
  lib_nat

theorem off_add (t2 t3 b2 b3 : Nat) : Off (t2 + b2) (t3 + b3) = Off t2 t3 + Off b2 b3 := by
  show 4 * (t2 + b2) + 5 * (t3 + b3) = 4 * t2 + 5 * t3 + (4 * b2 + 5 * b3)
  lib_nat

theorem red (F : Nat → Bool) (hF : Per6 F) (hW : Wp F) (n v : Nat) : Dpow 1 n F v = Dpow 1 (md 6 n) F (md 6 v) := by
  rw [pow_md F hF hW n v]; exact per_md _ (Dpow_per 1 _ F hF) v

theorem md2 (a b : Nat) : md 6 (md 6 a + md 6 b) = md 6 (a + b) := by
  rw [md_add_l h6, md_add_r h6]

theorem md3 (a b c : Nat) : md 6 (md 6 a + md 6 b + md 6 c) = md 6 (a + b + c) := by
  rw [md_add_r h6, Nat.add_assoc, md_add_l h6, Nat.add_comm (md 6 b) c, ← Nat.add_assoc, md_add_r h6,
    Nat.add_right_comm]

theorem z3_of (nb ob : Nat) (h : md 3 (ob + 2 * nb) = 0) : z3 (md 6 nb) (md 6 ob) = true := by
  have s1 := spec 6 ob
  have s2 := spec 6 nb
  have e : ob + 2 * nb = md 6 ob + 2 * md 6 nb + 3 * (2 * dv 6 ob + 4 * dv 6 nb) := by
    generalize dv 6 ob = A at s1
    generalize md 6 ob = B at s1
    generalize dv 6 nb = C at s2
    generalize md 6 nb = D at s2
    rw [s1, s2]; lib_nat
  rw [e, md_add_mul h3] at h
  show Nat.beq ((md 6 ob + 2 * md 6 nb) % 3) 0 = true
  rw [LibNatMod.mod_eq_md h3, h]; rfl

/-- **kap is affine along zero-mod-3 blocks.** -/
theorem kap_aff (g : Nat → Bool) (hg : Per6 g) (t0 t1 t2 t3 b0 b1 b2 b3 c0 c1 c2 c3 M : Nat)
    (hM : Nof t0 t1 t2 t3 = M + 2)
    (zb : md 3 (Off b2 b3 + 2 * Nof b0 b1 b2 b3) = 0) (zc : md 3 (Off c2 c3 + 2 * Nof c0 c1 c2 c3) = 0) :
    kap g (t0 + b0 + c0) (t1 + b1 + c1) (t2 + b2 + c2) (t3 + b3 + c3) =
      xor (xor (kap g (t0 + b0) (t1 + b1) (t2 + b2) (t3 + b3)) (kap g (t0 + c0) (t1 + c1) (t2 + c2) (t3 + c3)))
        (kap g t0 t1 t2 t3) := by
  have hF : Per6 (Dpow 1 (M + 2) g) := Dpow_per 1 _ g hg
  have hW : Wp (Dpow 1 (M + 2) g) := Wp_pow g hg M
  have E : ∀ d0 d1 d2 d3, kap g (t0 + d0) (t1 + d1) (t2 + d2) (t3 + d3) =
      Dpow 1 (Nof d0 d1 d2 d3) (Dpow 1 (M + 2) g) (Off t2 t3 + Off d2 d3) := by
    intro d0 d1 d2 d3
    show Dpow 1 (Nof (t0 + d0) (t1 + d1) (t2 + d2) (t3 + d3)) g (Off (t2 + d2) (t3 + d3)) = _
    rw [nof_add, hM, off_add, Dpow_add]
  have E0 : kap g t0 t1 t2 t3 = Dpow 1 (M + 2) g (Off t2 t3) := by
    show Dpow 1 (Nof t0 t1 t2 t3) g (Off t2 t3) = _
    rw [hM]
  have ebc : ∀ (x y z : Nat), x + y + z = x + (y + z) := fun x y z => Nat.add_assoc x y z
  rw [ebc t0, ebc t1, ebc t2, ebc t3, E, E, E, E0]
  have nbc : Nof (b0 + c0) (b1 + c1) (b2 + c2) (b3 + c3) = Nof b0 b1 b2 b3 + Nof c0 c1 c2 c3 := by
    rw [nof_add]; exact Nat.add_comm _ _
  have obc : Off (b2 + c2) (b3 + c3) = Off b2 b3 + Off c2 c3 := by rw [Nat.add_comm b2, Nat.add_comm b3, off_add, Nat.add_comm]
  rw [nbc, obc, ← Nat.add_assoc]
  generalize Dpow 1 (M + 2) g = F at hF hW
  generalize Nof b0 b1 b2 b3 = nb at zb
  generalize Nof c0 c1 c2 c3 = nc at zc
  generalize Off b2 b3 = ob at zb
  generalize Off c2 c3 = oc at zc
  generalize Off t2 t3 = v
  have A := aff_f F hF hW (md 6 nb) (md 6 ob) (md 6 nc) (md 6 oc) (md_lt h6 _) (md_lt h6 _) (md_lt h6 _) (md_lt h6 _)
    (z3_of nb ob zb) (z3_of nc oc zc) (md 6 v) (md_lt h6 _)
  rw [red F hF hW (md 6 nb + md 6 nc), md2, md3, ← red F hF hW,
    red F hF hW (md 6 nb), md2, LibMod.md_md h6, ← red F hF hW,
    red F hF hW (md 6 nc), md2, LibMod.md_md h6, ← red F hF hW,
    ← per_md F hF v] at A
  exact A

end LibAccMixKapAff

#print axioms LibAccMixKapAff.h3
#print axioms LibAccMixKapAff.nof_add
#print axioms LibAccMixKapAff.off_add
#print axioms LibAccMixKapAff.red
#print axioms LibAccMixKapAff.md2
#print axioms LibAccMixKapAff.md3
#print axioms LibAccMixKapAff.z3_of
#print axioms LibAccMixKapAff.kap_aff
