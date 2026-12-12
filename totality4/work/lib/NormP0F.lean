/-
  lib/NormP0F.lean — T46 shared library (G1535e, theta series of x² + c·y²): half counts and the Eisenstein identity.

  For c = c' + 1 ≥ 2 the units are ±1; RH counts one point of each pair ±w (LibNormPiF.hpos):
    RH c' n        #{(x, y) : x² + (c'+1)y² = n, hpos x y}
    RZ_eq_RH       n ≥ 1 ⇒ RZ = RH + RH
    H_*            split / inert / ramified relations for RH
    RH_eig         prime data (split: χ(p) = 1, N(π) = p, p ∤ 4c; inert: χ(p) = −1; ramified: χ(p) = 0, N(π) = p, p ∣ N(w) ⇒ π ∣ w)
                   ⇒ RH is a T_p eigenvector with eigenvalue χ(p) + 1
    theta_eis      … and RH 1 = 1  ⇒  RH(n) = Σ_{d ∣ n} χ(d) for n > 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormP0E
import lib.NormPiF

namespace LibNormP0F
open LibMod LibSumScale LibGcd LibIntBox LibNormPiA LibNormP0B LibNormP0C LibNormP0D LibNormP0E LibNormPiF

def RH (c' n : Nat) : Nat := CntZ (fun x y => hpos x y && ieq (N0 (c' + 1) x y) (n : Int)) (Bx c' n)

theorem N0_neg (c : Nat) (x y : Int) : N0 c (-x) (-y) = N0 c x y := by unfold N0; lib_int

theorem N0_zero (c : Nat) : N0 c 0 0 = 0 := by unfold N0; lib_int

theorem RZ_eq_RH (c' : Nat) {n : Nat} (hn : 0 < n) : RZ c' n = RH c' n + RH c' n := by
  have hsym : CntZ (fun x y => hpos (-x) (-y) && ieq (N0 (c' + 1) x y) (n : Int)) (Bx c' n) = RH c' n := by
    unfold RH
    refine count_bij_Z _ _ _ _ (fun x y => (-x, -y)) (fun x y => (-x, -y)) (fun x y hx hy hP => ?_) (fun x y hx hy hQ => ?_)
    · refine ⟨by rw [natAbs_neg']; exact hx, by rw [natAbs_neg']; exact hy, ?_, by show (- -x, - -y) = (x, y); rw [neg_neg', neg_neg']⟩
      show (hpos (-x) (-y) && ieq (N0 (c' + 1) (-x) (-y)) (n : Int)) = true
      rw [N0_neg]; exact hP
    · refine ⟨by rw [natAbs_neg']; exact hx, by rw [natAbs_neg']; exact hy, ?_, by show (- -x, - -y) = (x, y); rw [neg_neg', neg_neg']⟩
      show (hpos (- -x) (- -y) && ieq (N0 (c' + 1) (-x) (-y)) (n : Int)) = true
      rw [neg_neg', neg_neg', N0_neg]; exact hQ
  suffices H : RZ c' n = RH c' n + CntZ (fun x y => hpos (-x) (-y) && ieq (N0 (c' + 1) x y) (n : Int)) (Bx c' n) by
    rw [H, hsym]
  unfold RZ RH CntZ
  rw [← LibCountBij.S1_add2]
  refine S1_ext _ _ _ (fun i _ => ?_)
  generalize dz (Bx c' n) (dv (Bx c' n + Bx c' n + 1) i) = x
  generalize dz (Bx c' n) (md (Bx c' n + Bx c' n + 1) i) = y
  show cond (ieq (N0 (c' + 1) x y) (n : Int)) 1 0
    = cond (hpos x y && ieq (N0 (c' + 1) x y) (n : Int)) 1 0 + cond (hpos (-x) (-y) && ieq (N0 (c' + 1) x y) (n : Int)) 1 0
  cases e : ieq (N0 (c' + 1) x y) (n : Int)
  · cases hpos x y <;> cases hpos (-x) (-y) <;> rfl
  · have hp := hpos_pair x y (fun hx hy => by
      have := eq_of_ieq e
      rw [hx, hy, N0_zero] at this
      rw [show n = 0 from Int.ofNat.inj this.symm] at hn; exact Nat.lt_irrefl 0 hn)
    cases h1 : hpos x y <;> cases h2 : hpos (-x) (-y) <;> rw [h1, h2] at hp <;> first | rfl | exact hp.symm

theorem RH_zero (c' : Nat) : RH c' 0 = 0 := by
  unfold RH; rw [show Bx c' 0 = 0 by unfold Bx; lib_nat]; rfl

section
variable {c' : Nat} {u v : Int} {p : Nat}

theorem H_split_ndvd (hp : N0 (c' + 1) u v = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hD : ¬ p ∣ 4 * (c' + 1))
    {n : Nat} (hn : ¬ p ∣ n) : RH c' (p * n) = RH c' n + RH c' n := by
  have hn0 := pos_of_ndvd hn
  have h := split_ndvd hp hp1 hP hD hn
  rw [RZ_eq_RH c' (pos_mul (Nat.lt_trans Nat.zero_lt_one hp1) hn0), RZ_eq_RH c' hn0] at h
  exact half_eq h

theorem H_split_dvd (hp : N0 (c' + 1) u v = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hD : ¬ p ∣ 4 * (c' + 1))
    (m : Nat) : RH c' (p * (p * m)) + RH c' m = RH c' (p * m) + RH c' (p * m) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  cases m with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, RH_zero]
  | succ k =>
    have h := split_dvd hp hp1 hP hD (k + 1)
    have m0 : 0 < k + 1 := Nat.zero_lt_succ k
    rw [RZ_eq_RH c' (pos_mul hp0 (pos_mul hp0 m0)), RZ_eq_RH c' m0, RZ_eq_RH c' (pos_mul hp0 m0)] at h
    exact half_eq (by rw [show RH c' (p * (p * (k + 1))) + RH c' (k + 1) + (RH c' (p * (p * (k + 1))) + RH c' (k + 1))
      = RH c' (p * (p * (k + 1))) + RH c' (p * (p * (k + 1))) + (RH c' (k + 1) + RH c' (k + 1)) by lib_nat, h])

end

theorem H_inert_zero {c' p : Nat} (hp0 : 0 < p) (hI : ∀ x y : Int, IDv (p : Int) (N0 (c' + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
    {n : Nat} (hn : ¬ p ∣ n) : RH c' (p * n) = 0 := by
  have h := inert_zero hp0 hI hn
  rw [RZ_eq_RH c' (pos_mul hp0 (pos_of_ndvd hn))] at h
  exact half_eq (by rw [h])

theorem H_inert_scale {c' p : Nat} (hp0 : 0 < p) (hI : ∀ x y : Int, IDv (p : Int) (N0 (c' + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
    (m : Nat) : RH c' (p * (p * m)) = RH c' m := by
  cases m with
  | zero => rw [Nat.mul_zero, Nat.mul_zero]
  | succ k =>
    have h := inert_scale hp0 hI (k + 1)
    rw [RZ_eq_RH c' (pos_mul hp0 (pos_mul hp0 (Nat.zero_lt_succ k))), RZ_eq_RH c' (Nat.zero_lt_succ k)] at h
    exact half_eq h

theorem H_ram {c' p : Nat} {u v : Int} (hp : N0 (c' + 1) u v = (p : Int)) (hp0 : 0 < p)
    (hR : ∀ x y : Int, IDv (p : Int) (N0 (c' + 1) x y) → piB (c' + 1) u v p x y = true) (n : Nat) : RH c' (p * n) = RH c' n := by
  cases n with
  | zero => rw [Nat.mul_zero]
  | succ k =>
    have h := ram hp hp0 hR (k + 1)
    rw [RZ_eq_RH c' (pos_mul hp0 (Nat.zero_lt_succ k)), RZ_eq_RH c' (Nat.zero_lt_succ k)] at h
    exact half_eq h

open LibInt LibHeckeOp in
/-- **Theta series = Eisenstein series**: the half representation numbers of x² + (c'+1)y² give a Hecke eigenvector. -/
theorem RH_eig (c' : Nat) (χ : Nat → Int)
    (hpr : ∀ p, LibPrimePow.Prime p →
      (χ p = 1 ∧ (∃ u v : Int, N0 (c' + 1) u v = (p : Int)) ∧ ¬ p ∣ 4 * (c' + 1))
      ∨ (χ p = -1 ∧ ∀ x y : Int, IDv (p : Int) (N0 (c' + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
      ∨ (χ p = 0 ∧ ∃ u v : Int, N0 (c' + 1) u v = (p : Int) ∧
          ∀ x y : Int, IDv (p : Int) (N0 (c' + 1) x y) → piB (c' + 1) u v p x y = true)) :
    ∀ p, LibPrimePow.Prime p → ∀ n, hk intR p (intR.mul (χ p) (LibDivFun.one1 intR p)) (fun n => (RH c' n : Int)) n
      = intR.mul (intR.add (χ p) (LibDivFun.one1 intR p)) (RH c' n : Int) := by
  intro p hp n
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  have mdz : ∀ {k : Nat}, Nat.beq (md p k) 0 = false → ¬ p ∣ k := fun {k} eb hd => by
    rw [md_zero_of_dvd hp0 hd, LibMod.beq_self] at eb; exact Bool.noConfusion eb
  have mdt : ∀ {k : Nat}, Nat.beq (md p k) 0 = true → k = p * dv p k := fun {k} eb => by
    have sn := spec p k
    rw [Nat.eq_of_beq_eq_true eb, Nat.add_zero] at sn; exact sn
  unfold hk
  rcases hpr p hp with ⟨hc, ⟨u, v, huv⟩, hD⟩ | ⟨hc, hI⟩ | ⟨hc, u, v, huv, hR⟩
  · rw [hc]
    cases eb : Nat.beq (md p n) 0
    · show (RH c' (p * n) : Int) + 0 = (1 + 1) * (RH c' n : Int)
      rw [H_split_ndvd huv hp.1 hp.2 hD (mdz eb), LibTwoSqJacobi.cast_add]
      generalize (RH c' n : Int) = X; lib_int
    · show (RH c' (p * n) : Int) + 1 * 1 * (RH c' (dv p n) : Int) = (1 + 1) * (RH c' n : Int)
      have sn := mdt eb
      generalize dv p n = m at sn ⊢
      subst sn
      have hI' : (RH c' (p * (p * m)) : Int) + (RH c' m : Int) = (RH c' (p * m) : Int) + (RH c' (p * m) : Int) :=
        congrArg (fun x : Nat => (x : Int)) (H_split_dvd huv hp.1 hp.2 hD m)
      generalize (RH c' (p * (p * m)) : Int) = X at hI' ⊢
      generalize (RH c' m : Int) = Y at hI' ⊢
      generalize (RH c' (p * m) : Int) = Z at hI' ⊢
      have hX : X = Z + Z - Y := by rw [← hI']; lib_int
      rw [hX]; lib_int
  · rw [hc]
    cases eb : Nat.beq (md p n) 0
    · show (RH c' (p * n) : Int) + 0 = (-1 + 1) * (RH c' n : Int)
      rw [H_inert_zero hp0 hI (mdz eb)]
      show (0 : Int) + 0 = (-1 + 1) * (RH c' n : Int)
      generalize (RH c' n : Int) = X; lib_int
    · show (RH c' (p * n) : Int) + -1 * 1 * (RH c' (dv p n) : Int) = (-1 + 1) * (RH c' n : Int)
      have sn := mdt eb
      generalize dv p n = m at sn ⊢
      subst sn
      rw [H_inert_scale hp0 hI m]
      generalize (RH c' m : Int) = X; generalize (RH c' (p * m) : Int) = Y; lib_int
  · rw [hc]
    cases eb : Nat.beq (md p n) 0
    · show (RH c' (p * n) : Int) + 0 = (0 + 1) * (RH c' n : Int)
      rw [H_ram huv hp0 hR n]
      generalize (RH c' n : Int) = X; lib_int
    · show (RH c' (p * n) : Int) + 0 * 1 * (RH c' (dv p n) : Int) = (0 + 1) * (RH c' n : Int)
      rw [H_ram huv hp0 hR n]
      generalize (RH c' n : Int) = X; generalize (RH c' (dv p n) : Int) = Y; lib_int

theorem theta_eis (c' : Nat) (χ : Nat → Int) (hχ : LibDirTwist.CMult LibInt.intR χ)
    (hpr : ∀ p, LibPrimePow.Prime p →
      (χ p = 1 ∧ (∃ u v : Int, N0 (c' + 1) u v = (p : Int)) ∧ ¬ p ∣ 4 * (c' + 1))
      ∨ (χ p = -1 ∧ ∀ x y : Int, IDv (p : Int) (N0 (c' + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
      ∨ (χ p = 0 ∧ ∃ u v : Int, N0 (c' + 1) u v = (p : Int) ∧
          ∀ x y : Int, IDv (p : Int) (N0 (c' + 1) x y) → piB (c' + 1) u v p x y = true))
    (h1 : RH c' 1 = 1) {n : Nat} (hn : 0 < n) :
    (RH c' n : Int) = LibEisGen.e LibInt.intR χ (LibDivFun.one1 LibInt.intR) n :=
  LibEisGen.eis_unique2 LibInt.intR χ (LibDivFun.one1 LibInt.intR) hχ (LibEisBridge.one1_cmult LibInt.intR) (fun n => (RH c' n : Int))
    (RH_eig c' χ hpr) (by show ((RH c' 1 : Nat) : Int) = 1; rw [h1]; rfl) hn

end LibNormP0F

#print axioms LibNormP0F.N0_neg
#print axioms LibNormP0F.N0_zero
#print axioms LibNormP0F.RZ_eq_RH
#print axioms LibNormP0F.RH_zero
#print axioms LibNormP0F.H_split_ndvd
#print axioms LibNormP0F.H_split_dvd
#print axioms LibNormP0F.H_inert_zero
#print axioms LibNormP0F.H_inert_scale
#print axioms LibNormP0F.H_ram
#print axioms LibNormP0F.RH_eig
#print axioms LibNormP0F.theta_eis
