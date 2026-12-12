/-
  ym/HeatCg — T45, G78m route (f), part 6c(iv-b): the exact heat-product formula for the truncated heat list.
    4 q² c_n(H·H) = Σ_{D<L} μ_D Σ_{i<L−D} cg(i, i+D, n) · (M² − D²) Q^{M²+D²},   M = 2i + D + 2,  μ_0 = 1, μ_{D+1} = 2,
  with cg(i, i+D, n) = 0 for D > n and cg(i, i+D, n) = lp n (2i + D) for D ≤ n (the classical SU(2) heat formula:
  inner window |d| ≤ n, outer Gaussian tail M ≥ n + 2, M ≡ n).  Lean 4 core only, no axioms.
-/
import ym.CgCorrG
import ym.HeatR
import ym.L1Full

namespace HeatCg

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSum CgCorr CgCorrG HeatR CgSplit MigdalCone

variable {R : Type} (K : DetChain.CRing R)

/-! ### the Clebsch–Gordan count on a diagonal -/

theorem lp_lt : ∀ m t, t < m → lp m t = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | m + 1, t + 1, h => lp_lt m t (Nat.lt_of_succ_lt_succ h)

theorem lp_shift : ∀ n r, lp n (n + r) = ev r
  | 0, r => by rw [Nat.zero_add]; rfl
  | n + 1, r => by
    rw [show n + 1 + r = (n + r) + 1 by lib_nat]
    exact lp_shift n r

theorem ev_add2 : ∀ i r, ev (2 * i + r) = ev r
  | 0, r => by rw [show 2 * 0 + r = r by lib_nat]
  | i + 1, r => by
    rw [show 2 * (i + 1) + r = (2 * i + r) + 2 by lib_nat]
    exact ev_add2 i r

theorem cg_near (i D n : Nat) (h : D ≤ n) : Fusion.cg i (i + D) n = lp n (i + (i + D)) := by
  have e := cg_split i (i + D) n
  rw [dist_add, lp_lt (n + 2) D (Nat.lt_of_le_of_lt h (Nat.lt_succ_of_lt (Nat.lt_succ_self n))), Nat.add_zero] at e
  exact e

theorem cg_far (i D n : Nat) (h : n < D) : Fusion.cg i (i + D) n = 0 := by
  have e := cg_split i (i + D) n
  rw [dist_add] at e
  match LibNatSub.le_ex h with
  | ⟨r, hr⟩ =>
    have hl : lp n (i + (i + D)) = lp (n + 2) D := by
      rw [hr, show i + (i + (n + 1 + r)) = n + (2 * i + (1 + r)) by lib_nat, lp_shift, ev_add2]
      cases r with
      | zero => exact (lp_lt (n + 2) (n + 1) (Nat.lt_succ_self _)).symm
      | succ r' =>
        rw [show n + 1 + (r' + 1) = (n + 2) + r' by lib_nat, lp_shift, show 1 + (r' + 1) = r' + 2 by lib_nat]
        rfl
    rw [hl] at e
    exact L1Full.cancel_add_r _ _ 0 (by rw [Nat.zero_add]; exact e)

/-! ### heat list, diagonal by diagonal -/

theorem dotG_heat (Q : R) (Φ : Nat → Nat → R) (D m : Nat) :
    K.mul (cN K 4) (K.mul (dotG K (hl K Q (D + m)) (hl K Q (D + m)) Φ D) (pwR K (K.mul Q Q) 2))
      = QBinom.sumN K (fun i => K.mul (Φ i (i + D)) (wgt K Q (i + (i + D) + 2) D)) m := by
  have e1 : dotG K (hl K Q (D + m)) (hl K Q (D + m)) Φ D
      = QBinom.sumN K (fun i => K.mul (co K (hl K Q (D + m)) i)
          (K.mul (co K (hl K Q (D + m)) (i + D)) (Φ i (i + D)))) m := by
    show dot K 0 _ _ = _
    rw [dot0_B K _ _ (D + m) (by rw [len_hl]; exact Nat.le_refl _)]
    rw [show D + m = m + D from Nat.add_comm D m]
    exact sumN_stab K _ m (fun T hT => by
      show K.mul (co K (hl K Q (m + D)) T) (K.mul (co K (hl K Q (m + D)) (T + D)) (Φ T (T + D))) = K.zero
      rw [co_ge' K _ (T + D) (by rw [len_hl]; exact Nat.add_le_add_right hT D)]
      lib_ring) D
  rw [e1, ← ThetaDup5.sumN_mulc, ← QBinom.sumN_mul]
  apply ThetaDup3.sumN_ext_lt
  intro i hi
  show K.mul (cN K 4) (K.mul (K.mul (co K (hl K Q (D + m)) i)
    (K.mul (co K (hl K Q (D + m)) (i + D)) (Φ i (i + D)))) (pwR K (K.mul Q Q) 2)) = _
  rw [co_hl K Q (D + m) i (Nat.lt_of_lt_of_le hi (Nat.le_add_left m D)),
    co_hl K Q (D + m) (i + D) (by rw [Nat.add_comm i D]; exact Nat.add_lt_add_left hi D)]
  have hp := heat_pair4 K Q i (i + D)
  rw [dist_add] at hp
  rw [← hp]
  generalize Hh K Q i = a; generalize Hh K Q (i + D) = b; generalize Φ i (i + D) = f
  generalize cN K 4 = c; generalize pwR K (K.mul Q Q) 2 = p
  lib_ring

/-- the same, for any L ≥ D -/
theorem dotG_heatL (Q : R) (Φ : Nat → Nat → R) (L D : Nat) (h : D ≤ L) :
    K.mul (cN K 4) (K.mul (dotG K (hl K Q L) (hl K Q L) Φ D) (pwR K (K.mul Q Q) 2))
      = QBinom.sumN K (fun i => K.mul (Φ i (i + D)) (wgt K Q (i + (i + D) + 2) D)) (L - D) := by
  have e := dotG_heat K Q Φ D (L - D)
  rw [LibNatSub.add_sub_of_le h] at e
  exact e

/-- multiplicity: once on the diagonal, twice off it -/
def mulS : Nat → R → R
  | 0, S => S
  | _ + 1, S => K.add S S

def cgw (Q : R) (n D i : Nat) : R := K.mul (cN K (Fusion.cg i (i + D) n)) (wgt K Q (i + (i + D) + 2) D)

/-- **exact heat-product formula** -/
theorem cgc_heat (Q : R) (n L : Nat) :
    K.mul (cN K 4) (K.mul (cgc K (hl K Q L) (hl K Q L) n) (pwR K (K.mul Q Q) 2))
      = QBinom.sumN K (fun D => mulS K D (QBinom.sumN K (fun i => cgw K Q n D i) (L - D))) L := by
  have e0 : cgc K (hl K Q L) (hl K Q L) n = corrG K (hl K Q L) (hl K Q L) (fun j k => cN K (Fusion.cg j k n)) := rfl
  rw [e0, corr_sumG K _ _ _ L (by rw [len_hl]; exact Nat.le_refl L) (by rw [len_hl]; exact Nat.le_refl L),
    ← ThetaDup5.sumN_mulc, ← QBinom.sumN_mul]
  apply ThetaDup3.sumN_ext_lt
  intro D hD
  have hle : D ≤ L := Nat.le_of_lt hD
  cases D with
  | zero =>
    show K.mul (cN K 4) (K.mul (dotG K (hl K Q L) (hl K Q L) (fun j k => cN K (Fusion.cg j k n)) 0)
      (pwR K (K.mul Q Q) 2)) = _
    rw [dotG_heatL K Q _ L 0 hle]
    rfl
  | succ D' =>
    show K.mul (cN K 4) (K.mul (K.add (dotG K (hl K Q L) (hl K Q L) (fun j k => cN K (Fusion.cg j k n)) (D' + 1))
      (dotG K (hl K Q L) (hl K Q L) (tr (fun j k => cN K (Fusion.cg j k n))) (D' + 1))) (pwR K (K.mul Q Q) 2)) = _
    have s1 := dotG_heatL K Q (fun j k => cN K (Fusion.cg j k n)) L (D' + 1) hle
    have s2 := dotG_heatL K Q (tr (fun j k => cN K (Fusion.cg j k n))) L (D' + 1) hle
    have s3 : QBinom.sumN K (fun i => K.mul (tr (fun j k => cN K (Fusion.cg j k n)) i (i + (D' + 1)))
        (wgt K Q (i + (i + (D' + 1)) + 2) (D' + 1))) (L - (D' + 1))
        = QBinom.sumN K (fun i => cgw K Q n (D' + 1) i) (L - (D' + 1)) :=
      QBinom.sumN_ext K _ _ (fun i => by
        show K.mul (cN K (Fusion.cg (i + (D' + 1)) i n)) _ = K.mul (cN K (Fusion.cg i (i + (D' + 1)) n)) _
        rw [L1Full.cg_comm]) _
    rw [s3] at s2
    show _ = K.add (QBinom.sumN K (fun i => cgw K Q n (D' + 1) i) (L - (D' + 1)))
      (QBinom.sumN K (fun i => cgw K Q n (D' + 1) i) (L - (D' + 1)))
    have s1' : K.mul (cN K 4) (K.mul (dotG K (hl K Q L) (hl K Q L) (fun j k => cN K (Fusion.cg j k n)) (D' + 1))
        (pwR K (K.mul Q Q) 2)) = QBinom.sumN K (fun i => cgw K Q n (D' + 1) i) (L - (D' + 1)) := s1
    have hS : K.add (QBinom.sumN K (fun i => cgw K Q n (D' + 1) i) (L - (D' + 1)))
        (QBinom.sumN K (fun i => cgw K Q n (D' + 1) i) (L - (D' + 1)))
        = K.add (K.mul (cN K 4) (K.mul (dotG K (hl K Q L) (hl K Q L) (fun j k => cN K (Fusion.cg j k n)) (D' + 1))
            (pwR K (K.mul Q Q) 2)))
          (K.mul (cN K 4) (K.mul (dotG K (hl K Q L) (hl K Q L) (tr (fun j k => cN K (Fusion.cg j k n))) (D' + 1))
            (pwR K (K.mul Q Q) 2))) := by rw [s1', s2]
    rw [hS]
    generalize dotG K (hl K Q L) (hl K Q L) (fun j k => cN K (Fusion.cg j k n)) (D' + 1) = u
    generalize dotG K (hl K Q L) (hl K Q L) (tr (fun j k => cN K (Fusion.cg j k n))) (D' + 1) = v
    generalize cN K 4 = c; generalize pwR K (K.mul Q Q) 2 = p
    lib_ring

end HeatCg

#print axioms HeatCg.lp_lt
#print axioms HeatCg.lp_shift
#print axioms HeatCg.ev_add2
#print axioms HeatCg.cg_near
#print axioms HeatCg.cg_far
#print axioms HeatCg.dotG_heat
#print axioms HeatCg.dotG_heatL
#print axioms HeatCg.cgc_heat
