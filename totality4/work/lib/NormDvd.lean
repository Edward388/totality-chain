/-
  lib/NormDvd.lean — T46 shared library: an element divides the determinant of its multiplication matrix
  (agent1 Trager norms: g(α) ∣ N(g(α)), and integer norms computed by decide).
  M v = γ v (mv, entries in any commutative ring):
    det_eig       det M · v_i = γ · Σ_j adj(M)_ij v_j
    norm_dvd      v_0 = 1 ⇒ det M = γ · w  (w = Σ_j adj(M)_0j v_j)
    norm_poly_dvd det g(M) = g(γ) · w  (g(M) by the matrix Horner scheme evM)
    norm_unit     det M a unit ⇒ γ a unit;  norm_ne_zero: det M ≠ 0 ⇒ γ ≠ 0
    int_norm_dvd  A an integer matrix, castZ A v = γ v, v_0 = 1 ⇒ castZ (det_Z A) = γ · w
    demo_norm     det [[0, 2], [1, 0]] = −2 over Int (so −2 = √2 · w), by decide
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetEigOps
import lib.DetPolyMap
import lib.DetHom

namespace LibNormDvd
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPoly LibDetTrick LibAdj LibDetEigOps

variable {R : Type} (K : CRing R)

/-- **det M · v_i = γ · Σ_j adj(M)_ij v_j** when M v = γ v. -/
theorem det_eig (n : Nat) (B : Nat → Nat → R) (γ : R) (v : Nat → R)
    (hB : ∀ j, j < n → mv K n B v j = K.mul γ (v j)) (i : Nat) (hi : i < n) :
    K.mul (det K n B) (v i) = K.mul γ (sum (toSemi K) (fun j => K.mul (adjL K n B i j) (v j)) (rng n)) := by
  have h1 := mmul_assoc (toSemi K) n (adjL K n B) B (fun k _ => v k) i 0
  have hr : mmul (toSemi K) n (adjL K n B) (mmul (toSemi K) n B (fun k _ => v k)) i 0
      = K.mul γ (sum (toSemi K) (fun j => K.mul (adjL K n B i j) (v j)) (rng n)) :=
    (mmul_congr_r K n (adjL K n B) _ (fun j _ => K.mul γ (v j)) i 0 (fun j hj => hB j hj)).trans
      ((sum_ext (toSemi K) _ (fun j => K.mul γ (K.mul (adjL K n B i j) (v j))) (fun j => by
        show K.mul (adjL K n B i j) (K.mul γ (v j)) = _; lib_ring) _).trans
        (mul_sum (toSemi K) γ (fun j => K.mul (adjL K n B i j) (v j)) _).symm)
  have hl : mmul (toSemi K) n (mmul (toSemi K) n (adjL K n B) B) (fun k _ => v k) i 0 = K.mul (det K n B) (v i) := by
    refine (mmul_congr_l K n (mmul (toSemi K) n (adjL K n B) B) (fun a b => K.mul (det K n B) (idM K a b))
      (fun k _ => v k) i 0 (fun j hj => ?_)).trans ?_
    · rw [adjL_left K n B i j hi hj, idM_symm]; lib_ring
    show sum (toSemi K) (fun j => K.mul (K.mul (det K n B) (idM K i j)) (v j)) (rng n) = _
    rw [← sum_idM K n v i hi]
    exact (sum_ext (toSemi K) _ (fun j => K.mul (det K n B) (K.mul (idM K i j) (v j))) (fun j => by lib_ring) _).trans
      (mul_sum (toSemi K) (det K n B) (fun j => K.mul (idM K i j) (v j)) _).symm
  rw [← hl, h1, hr]

/-- **γ divides the determinant of its multiplication matrix.** -/
theorem norm_dvd (n : Nat) (B : Nat → Nat → R) (γ : R) (v : Nat → R)
    (hB : ∀ j, j < n + 1 → mv K (n + 1) B v j = K.mul γ (v j)) (h0 : v 0 = K.one) :
    det K (n + 1) B = K.mul γ (sum (toSemi K) (fun j => K.mul (adjL K (n + 1) B 0 j) (v j)) (rng (n + 1))) := by
  have h := det_eig K (n + 1) B γ v hB 0 (Nat.succ_pos n)
  rw [h0] at h
  have e : det K (n + 1) B = K.mul (det K (n + 1) B) K.one := by lib_ring
  rw [e, h]

/-- **g(γ) divides det g(M).** -/
theorem norm_poly_dvd (n : Nat) (M : Nat → Nat → R) (γ : R) (v : Nat → R)
    (hM : ∀ j, j < n + 1 → mv K (n + 1) M v j = K.mul γ (v j)) (h0 : v 0 = K.one) (g : List R) :
    Exists fun w => det K (n + 1) (evM K (n + 1) M g) = K.mul (ev K g γ) w :=
  ⟨_, norm_dvd K n _ _ v (eig_poly K (n + 1) M γ v hM g) h0⟩

/-- **A unit norm makes γ a unit.** -/
theorem norm_unit (n : Nat) (B : Nat → Nat → R) (γ : R) (v : Nat → R)
    (hB : ∀ j, j < n + 1 → mv K (n + 1) B v j = K.mul γ (v j)) (h0 : v 0 = K.one)
    (u : R) (hu : K.mul (det K (n + 1) B) u = K.one) :
    Exists fun w => K.mul γ w = K.one :=
  ⟨K.mul (sum (toSemi K) (fun j => K.mul (adjL K (n + 1) B 0 j) (v j)) (rng (n + 1))) u, by
    rw [norm_dvd K n B γ v hB h0] at hu
    rw [← hu]; lib_ring⟩

/-- **A nonzero norm makes γ nonzero.** -/
theorem norm_ne_zero (n : Nat) (B : Nat → Nat → R) (γ : R) (v : Nat → R)
    (hB : ∀ j, j < n + 1 → mv K (n + 1) B v j = K.mul γ (v j)) (h0 : v 0 = K.one)
    (hne : ¬ det K (n + 1) B = K.zero) : ¬ γ = K.zero := fun hg => by
  rw [norm_dvd K n B γ v hB h0, hg] at hne
  exact hne (by lib_ring)

/-- **Integer norms**: castZ (det_Z A) = γ · w for an integer multiplication matrix A of γ. -/
theorem int_norm_dvd (n : Nat) (A : Nat → Nat → Int) (γ : R) (v : Nat → R)
    (hA : ∀ j, j < n + 1 → mv K (n + 1) (fun i k => castZ K (A i k)) v j = K.mul γ (v j)) (h0 : v 0 = K.one) :
    Exists fun w => castZ K (det LibInt.intR (n + 1) A) = K.mul γ w := by
  rw [LibDetHom.det_map LibInt.intR K (castZ K) (fun x y => LibCastZ.castZ_add K x y) (fun x y => LibCastZ.castZ_mul K x y)
    (fun x => LibCastZ.castZ_neg K x) rfl (by show K.add K.one K.zero = K.one; lib_ring) (n + 1)]
  exact ⟨_, norm_dvd K n _ γ v hA h0⟩

/-- **Example**: the multiplication matrix of √2 on (1, √2) has determinant −2. -/
theorem demo_norm : det LibInt.intR 2 LibDetPolyMap.demoA = -2 := by decide

end LibNormDvd

#print axioms LibNormDvd.det_eig
#print axioms LibNormDvd.norm_dvd
#print axioms LibNormDvd.norm_poly_dvd
#print axioms LibNormDvd.norm_unit
#print axioms LibNormDvd.norm_ne_zero
#print axioms LibNormDvd.int_norm_dvd
#print axioms LibNormDvd.demo_norm
