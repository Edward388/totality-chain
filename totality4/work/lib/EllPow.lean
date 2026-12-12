/-
  lib/EllPow.lean — T46 shared library (G1735, G1737, G1738, G1739): ℓ-th powers and ℓ-th roots of unity in 𝔽_p
  (p = k m + 1 prime, k m = ℓE, ℓ = n + 2).

    pow_mul_ell    y^ℓ z^ℓ = (yz)^ℓ;   inv_pow_ell  x = y^ℓ (y ≠ 0), x x′ = 1 ⇒ x′ = y′^ℓ
    sym_mul_fp     (xy)^E = x^E y^E
    sym_root_fp    x ≠ 0 ⇒ (x^E)^ℓ = 1
    roots_ell      ∃ w, w^ℓ = 1 and every y with y^ℓ = 1 is w^a
    cube_crit      ℓ = 3: x ≠ 0 is a cube ⇔ x^((p−1)/3) = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerEll

namespace LibEllPow
open DetChain LibRing LibMod LibZp LibEulerCrit LibOrd

variable (m : Nat)

theorem pow_mul_ell (N : Nat) (y z : ZN (k m)) :
    (znR (k m)).mul (pw (znR (k m)) y N) (pw (znR (k m)) z N) = pw (znR (k m)) ((znR (k m)).mul y z) N :=
  (LibEuler.mul_pw_r (znR (k m)) y z N).symm

theorem inv_pow_ell (hp : Prime1 (k m)) (N : Nat) (x x' y : ZN (k m)) (hy : y ≠ (znR (k m)).zero)
    (hxy : x = pw (znR (k m)) y N) (hx : (znR (k m)).mul x x' = (znR (k m)).one) : ∃ y', x' = pw (znR (k m)) y' N := by
  let F := znR (k m)
  obtain ⟨y', hy'⟩ := zp_inv (k m) hp y hy
  refine ⟨y', ?_⟩
  have e : F.mul (pw F y' N) x = F.one := by
    rw [hxy, pow_mul_ell, show F.mul y' y = F.one by rw [← hy']; lib_ring, LibFermat.pw_one]
  have : x' = F.mul (F.mul (pw F y' N) x) x' := by rw [e]; lib_ring
  rw [this, show F.mul (F.mul (pw F y' N) x) x' = F.mul (pw F y' N) (F.mul x x') by lib_ring, hx]; lib_ring

theorem sym_mul_fp (E : Nat) (x y : ZN (k m)) :
    pw (znR (k m)) ((znR (k m)).mul x y) E = (znR (k m)).mul (pw (znR (k m)) x E) (pw (znR (k m)) y E) :=
  LibEuler.mul_pw_r (znR (k m)) x y E

variable (n : Nat) (hp : Prime1 (k m)) (E : Nat) (hE : k m = (n + 2) * E)

include hp hE in
/-- **(x^E)^ℓ = 1.** -/
theorem sym_root_fp (x : ZN (k m)) (hx : x ≠ (znR (k m)).zero) : pw (znR (k m)) (pw (znR (k m)) x E) (n + 2) = (znR (k m)).one := by
  rw [← LibEuler.pw_mul_r, Nat.mul_comm, ← hE]; exact LibRatSym.fq_pow_q1 (k m) hp x hx

include hp hE in
/-- **The ℓ-th roots of unity are the powers of one of them.** -/
theorem roots_ell : ∃ w : ZN (k m), pw (znR (k m)) w (n + 2) = (znR (k m)).one ∧
    ∀ y, pw (znR (k m)) y (n + 2) = (znR (k m)).one → ∃ a, y = pw (znR (k m)) w a := by
  let F := znR (k m)
  obtain ⟨g, hg, ho⟩ := LibFpPrimRoot.prim_root_Fp m hp
  have hgK : pw F g (k m) = F.one := (LibPrimRoot.pw_eq F g (k m)).symm.trans ho.2.1
  refine ⟨pw F g E, ?_, fun y hy => ?_⟩
  · rw [← LibEuler.pw_mul_r, Nat.mul_comm, ← hE, hgK]
  have hy0 : y ≠ F.zero := fun h => by
    rw [h, LibFrobCastZ.pw_zero_succ F] at hy; exact LibFpData.one_ne m hy.symm
  obtain ⟨j, _, hj⟩ := LibPrimGen.gen_all F (zp_noZD (k m) hp) hg ho (LibFpPrimRoot.unitsZ m)
    (LibFpPrimRoot.len_unitsZ m) (fun z hz => LibFpPrimRoot.mem_unitsZ m hz) y hy0
  have hE0 : 0 < E := by
    cases E with
    | zero => exact Nat.noConfusion (hE : k m = 0)
    | succ e => exact Nat.succ_pos e
  have hs := spec E j
  have hr := md_lt hE0 j
  generalize md E j = r at hs hr
  generalize dv E j = a at hs
  have hyr : pw F g ((n + 2) * r) = F.one := by
    have ex : j * (n + 2) = k m * a + (n + 2) * r := by rw [hs, hE]; lib_nat
    rw [← hj, ← LibEuler.pw_mul_r, ex, LibEuler.pw_add_r, LibEuler.pw_mul_r, hgK, LibFermat.pw_one] at hy
    rw [← hy]; show _ = F.mul F.one _; generalize pw F g ((n + 2) * r) = u; lib_ring
  cases r with
  | zero => exact ⟨a, by rw [← hj, hs, show E * a + 0 = E * a from rfl, LibEuler.pw_mul_r]⟩
  | succ r' =>
    have hlt : (n + 2) * (r' + 1) < k m := by
      rw [hE, Nat.mul_comm (n + 2), Nat.mul_comm (n + 2)]; exact LibEulerEll.lt_mul_r (r' + 1) E hr (n + 2) (Nat.succ_pos _)
    have hpos : 0 < (n + 2) * (r' + 1) := Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_left (n + 2) ((n + 2) * r'))
    exact absurd ((LibPrimRoot.pw_eq F g _).trans hyr) (ho.2.2 _ hpos hlt)

/-- **ℓ = 3: x ≠ 0 is a cube ⇔ x^((p−1)/3) = 1.** -/
theorem cube_crit (hp : Prime1 (k m)) (E : Nat) (hE : k m = 3 * E) (x : ZN (k m)) (hx : x ≠ (znR (k m)).zero) :
    (∃ y, x = pw (znR (k m)) y 3) ↔ pw (znR (k m)) x E = (znR (k m)).one :=
  ⟨fun ⟨y, hy⟩ => by
    have hy0 : y ≠ (znR (k m)).zero := fun h => hx (by rw [hy, h]; exact LibFrobCastZ.pw_zero_succ _ 2)
    rw [hy]; exact LibEulerEll.pow_ell_crit 1 m hp E hE y hy0,
   fun h => LibEulerEll.crit_pow_ell 1 m hp E hE x hx h⟩

end LibEllPow

#print axioms LibEllPow.pow_mul_ell
#print axioms LibEllPow.inv_pow_ell
#print axioms LibEllPow.sym_mul_fp
#print axioms LibEllPow.sym_root_fp
#print axioms LibEllPow.roots_ell
#print axioms LibEllPow.cube_crit
