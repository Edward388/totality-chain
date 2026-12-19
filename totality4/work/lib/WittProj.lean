/-
  lib/WittProj.lean — T46 shared library: the projection formula x · V y = V(F x · y) on Witt vectors over an arbitrary
  commutative ring (lib/WittF).
    adm_mul           products of admissible ghost sequences are admissible
    proj_formula      x · V y = V(F x · y)
  Proved in the universal ring Z[X_i, Y_i, Z_i] with lib/WittOps.proj_formula_w and carried over by evaluation.
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittFVp

namespace LibWittProj
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibWittExist
  LibFrobLift LibWittTeich LibWittF

theorem adm_mul {k : Nat} {R : Type} {K : CRing R} (F : FR k K) (Φ Ψ : Nat → R) (hΦ : Adm F Φ) (hΨ : Adm F Ψ) :
    Adm F (fun m => K.mul (Φ m) (Ψ m)) := fun n => by
  obtain ⟨s, hs⟩ := hΦ n
  obtain ⟨t, ht⟩ := hΨ n
  show Div K _ (n + 1) (sub K (K.mul (Φ (n + 1)) (Ψ (n + 1))) (F.σ.f (K.mul (Φ n) (Ψ n))))
  rw [F.σ.mul]
  generalize F.σ.f (Φ n) = a0 at hs ⊢; generalize F.σ.f (Ψ n) = b0 at ht ⊢
  generalize Φ (n + 1) = a1 at hs ⊢; generalize Ψ (n + 1) = b1 at ht ⊢
  refine ⟨K.add (K.mul s b1) (K.mul a0 t), ?_⟩
  generalize pw K (castN K (k + 2)) (n + 1) = v at hs ht ⊢
  have z : sub K (K.mul a1 b1) (K.mul a0 b0) = K.add (K.mul (sub K a1 a0) b1) (K.mul a0 (sub K b1 b0)) := by
    unfold sub; lib_ring
  rw [z, hs, ht]; lib_ring

variable {k : Nat} (hp : Prime1 (k + 1))

section Op
variable {S : Type} (L : CRing S)

/-- **The projection formula x · V y = V(F x · y).** -/
theorem proj_formula (x y : Nat → S) (n : Nat) : wmul hp L x (vsh L y) n = vsh L (wmul hp L (Fw hp L x) y) n := by
  let B := tw hp (3 * (n + 1 + 1))
  let V := VV hp (n + 1)
  let E : Ex := .mul (.v .x) (.v .y)
  let φ := evT hp L (asg (pr x y)) (3 * (n + 1 + 1))
  let W' : V3 → Nat → B.T := fun j => match j with
    | .x => V .x
    | .y => vsh B.K (V .y)
    | .z => vsh B.K (V .y)
  let Fx := wc B.F (fun m => ghost B.K k (V .x) (m + 1))
  let U : V3 → Nat → B.T := fun j => match j with
    | .x => Fx
    | .y => V .y
    | .z => V .y
  have hW : ∀ j i, B.F.σ.f (W' j i) = pw B.K (W' j i) (k + 2) := fun j i => by
    have hv : ∀ i, B.F.σ.f (vsh B.K (V .y) i) = pw B.K (vsh B.K (V .y) i) (k + 2) := fun i => by
      cases i with
      | zero => show B.F.σ.f B.K.zero = _; rw [B.F.σ.zero]; exact (zero_pw _ (k + 1)).symm
      | succ i => exact sig_vr hp _ _
    cases j with
    | x => exact sig_vr hp _ _
    | y => exact hv i
    | z => exact hv i
  have hA : Adm B.F (Ph B.K k E W') := adm_ph B.F W' hW E
  have hFx : Adm B.F (fun m => ghost B.K k (V .x) (m + 1)) := adm_B hp n .x
  have gFx : ∀ m, ghost B.K k Fx m = ghost B.K k (V .x) (m + 1) := wc_ghost B.F hp _ hFx
  have hU : Adm B.F (Ph B.K k E U) :=
    adm_congr B.F _ _ (fun m => by show _ = B.K.mul (ghost B.K k Fx m) _; rw [gFx m]; rfl)
      (adm_mul B.F _ _ hFx (adm_ph B.F V (fun _ _ => sig_vr hp _ _) (.v .y)))
  let A := wc B.F (Ph B.K k E W')
  let C := wc B.F (Ph B.K k E U)
  have key : ∀ m, m < n + 2 → A m = vsh B.K C m :=
    LibWittOps.proj_formula_w B.K k (fr_nzd B.F) n (V .x) (V .y) A Fx C
      (fun m _ => wc_ghost B.F hp _ hA m) (fun m _ => gFx m) (fun m _ => wc_ghost B.F hp _ hU m)
  have hxv : ∀ i, i < n + 1 + 1 → φ.f (V .x i) = x i := fun i hi => ev_vv hp L (pr x y) (n + 1) .x i hi
  have hyv : ∀ i, i < n + 1 + 1 → φ.f (V .y i) = y i := fun i hi => ev_vv hp L (pr x y) (n + 1) .y i hi
  have hvy : ∀ i, i < n + 1 + 1 → φ.f (vsh B.K (V .y) i) = vsh L y i := fun i hi => by
    rw [hm_vsh φ]
    cases i with
    | zero => rfl
    | succ i => exact hyv i (Nat.lt_of_succ_lt hi)
  have eL : wmul hp L x (vsh L y) n = φ.f (A n) := by
    rw [op_nat hp L B.F φ E W' hA n]
    exact op_ext hp L E _ _ n (fun j i hi => by
      have hi' : i < n + 1 + 1 := Nat.lt_of_lt_of_le hi (Nat.le_succ _)
      cases j with
      | x => exact (hxv i hi').symm
      | y => exact (hvy i hi').symm
      | z => exact (hvy i hi').symm)
  rw [eL, key n (Nat.lt_succ_of_lt (Nat.lt_succ_self n)), hm_vsh φ]
  cases n with
  | zero => rfl
  | succ n' =>
    show φ.f (C n') = wmul hp L (Fw hp L x) y n'
    rw [op_nat hp L B.F φ E U hU n']
    exact op_ext hp L E _ _ n' (fun j i hi => by
      have hi2 : i < n' + 1 + 1 + 1 := Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
      cases j with
      | x =>
        show φ.f (Fx i) = Fw hp L x i
        rw [frob_nat hp L B.F φ (V .x) hFx i]
        exact fw_ext hp L _ _ i (fun i' h' => hxv i' (Nat.lt_of_lt_of_le h' (Nat.succ_le_succ (Nat.le_trans hi (Nat.le_succ _)))))
      | y => exact hyv i hi2
      | z => exact hyv i hi2)

end Op
end LibWittProj

#print axioms LibWittProj.adm_mul
#print axioms LibWittProj.proj_formula
