/-
  lib/TPLambert.lean — T46 shared library, cycle 822 (G786): (1 − X^m)⁻¹ = Σ_k X^{mk} (TP N, m ≥ 1).

    shN m f        shift m times;  cv_shN_hi ((sh^m f ∗ g)_{k+m} = (f ∗ g)_k), cv_shN_lo (k < m ⇒ 0)
    gm m n         [m ∣ n]  (= cond (md m n = 0));  gm_shift, gm_low, gm_zero
    cv_geom_m      (δ₀ − δ_m) ∗ gm = δ₀
    tinv_geom_m    (1 − build(δ_m))⁻¹ = build(gm m),  coeff: [Xⁿ] = [m ∣ n]
  Lean 4 core only, no axioms.
-/
import lib.TPFrob

namespace LibTPLambert
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPInv

variable {R : Type} (K : CRing R)

def shN : Nat → (Nat → R) → Nat → R
  | 0, f => f
  | m + 1, f => sh K (shN m f)

theorem cv_shN_hi (f g : Nat → R) : ∀ m k, cv K (shN K m f) g (k + m) = cv K f g k
  | 0, k => rfl
  | m + 1, k => by
    show cv K (sh K (shN K m f)) g (k + m + 1) = _
    rw [cv_sh_l, cv_shN_hi f g m k]

theorem cv_shN_lo (f g : Nat → R) : ∀ m k, k < m → cv K (shN K m f) g k = K.zero
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | m + 1, 0, _ => cv_sh_l0 K _ g
  | m + 1, k + 1, h => by
    show cv K (sh K (shN K m f)) g (k + 1) = K.zero
    rw [cv_sh_l]; exact cv_shN_lo f g m k (Nat.lt_of_succ_lt_succ h)

def gm (m n : Nat) : R := cond (Nat.beq (LibMod.md m n) 0) K.one K.zero

theorem gm_shift {m : Nat} (hm : 0 < m) (k : Nat) : gm K m (k + m) = gm K m k := by
  show cond (Nat.beq (LibMod.md m (k + m)) 0) _ _ = cond (Nat.beq (LibMod.md m k) 0) _ _
  rw [show k + m = k + m * 1 from by rw [Nat.mul_one], LibMod.md_add_mul hm]

theorem gm_zero {m : Nat} (hm : 0 < m) : gm K m 0 = K.one := by
  show cond (Nat.beq (LibMod.md m 0) 0) _ _ = _
  rw [LibMod.md_of_lt hm hm]; rfl

theorem gm_low {m k : Nat} (hm : 0 < m) (h0 : 0 < k) (hk : k < m) : gm K m k = K.zero := by
  show cond (Nat.beq (LibMod.md m k) 0) _ _ = _
  rw [LibMod.md_of_lt hm hk, LibCharDiagz.beq_ne k 0 (Nat.ne_of_gt h0)]; rfl

/-- The sequence (δ₀ − δ_m)_k. -/
def um (m : Nat) : Nat → R := fun k => K.add (dl K K.one k) (K.neg (shN K m (dl K K.one) k))

theorem cv_dl1 (g : Nat → R) (k : Nat) : cv K (dl K K.one) g k = g k := by
  rw [cv_comm, cv_dl_r]; generalize g k = v; lib_ring

theorem cv_geom_m {m : Nat} (hm : 0 < m) (k : Nat) : cv K (um K m) (gm K m) k = dl K K.one k := by
  have lin : cv K (um K m) (gm K m) k = K.add (cv K (dl K K.one) (gm K m) k) (K.neg (cv K (shN K m (dl K K.one)) (gm K m) k)) := by
    rw [cv_ext K k (um K m) (fun i => K.add (dl K K.one i) (K.mul (K.neg K.one) (shN K m (dl K K.one) i))) _ _ (fun i => by
        show K.add _ (K.neg _) = K.add _ (K.mul (K.neg K.one) _); generalize shN K m (dl K K.one) i = v; lib_ring) (fun _ => rfl),
      cv_add_l, cv_smul_l]
    generalize cv K (shN K m (dl K K.one)) (gm K m) k = v; lib_ring
  rw [lin, cv_dl1]
  cases Nat.lt_or_ge k m with
  | inl hk =>
    rw [cv_shN_lo K _ _ m k hk]
    cases k with
    | zero => rw [gm_zero K hm]; show K.add K.one (K.neg K.zero) = K.one; lib_ring
    | succ k => rw [gm_low K hm (Nat.zero_lt_succ k) hk]; show K.add K.zero (K.neg K.zero) = K.zero; lib_ring
  | inr hk =>
    obtain ⟨j, rfl⟩ := LibNatSub.le_ex hk
    rw [Nat.add_comm m j, cv_shN_hi, cv_dl1, gm_shift K hm j]
    have hd : dl K K.one (j + m) = K.zero := by
      cases m with
      | zero => exact absurd hm (Nat.lt_irrefl 0)
      | succ m' => rfl
    rw [hd]; generalize gm K m j = v; lib_ring

theorem um_zero {m : Nat} (hm : 0 < m) : um K m 0 = K.one := by
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ m' => show K.add K.one (K.neg K.zero) = K.one; lib_ring

/-- **(1 − X^m)⁻¹ = Σ_k X^{mk}.** -/
theorem tinv_geom_m (N : Nat) {m : Nat} (hm : 0 < m) : tinv K N (build N (um K m)) = build N (gm K m) := by
  refine inv_unique (tpR K N) _ _ _ (mul_tinv K N _ (by rw [coeff_build K N _ 0 (Nat.zero_le N)]; exact um_zero K hm)) ?_
  exact build_ext N _ _ (fun k hk => by
    show cv K (coeff K N (build N (um K m))) (coeff K N (build N (gm K m))) k = dl K K.one k
    rw [cv_build_l K N _ _ k hk, cv_build_r K N _ _ k hk]
    exact cv_geom_m K hm k)

theorem coeff_tinv_geom_m (N : Nat) {m : Nat} (hm : 0 < m) (n : Nat) (hn : n ≤ N) :
    coeff K N (tinv K N (build N (um K m))) n = gm K m n := by
  rw [tinv_geom_m K N hm, coeff_build K N _ n hn]

end LibTPLambert

#print axioms LibTPLambert.cv_geom_m
#print axioms LibTPLambert.coeff_tinv_geom_m

#print axioms LibTPLambert.cv_shN_hi
#print axioms LibTPLambert.cv_shN_lo
#print axioms LibTPLambert.gm_shift
#print axioms LibTPLambert.gm_zero
#print axioms LibTPLambert.gm_low
#print axioms LibTPLambert.cv_dl1
#print axioms LibTPLambert.um_zero
#print axioms LibTPLambert.tinv_geom_m
