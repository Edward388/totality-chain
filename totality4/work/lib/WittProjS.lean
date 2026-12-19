/-
  lib/WittProjS.lean — T46 shared library: the projection formula x · V y ≈ V(F x · y) on Witt vectors over a
  commutative ring up to equivalence (lib/WittFS, lib/WittProj).
    proj_formula_s
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittFVS
import lib.WittProj

namespace LibWittProjS
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibWittExist
  LibCReal LibSRingEv LibWittSR LibWittGhostS LibWittF LibWittFS LibWittVshS LibWittProj

variable {T : Type} (S : SRing T) {k : Nat} (hp : Prime1 (k + 1))

/-- **x · V y ≈ V(F x · y).** -/
theorem proj_formula_s (x y : Nat → T) (n : Nat) :
    S.eqv (wmul_s hp S x (vsh_s S y) n) (vsh_s S (wmul_s hp S (Fw_s S hp x) y) n) := by
  let B := tw hp (3 * (n + 1 + 1))
  let V := VV hp (n + 1)
  let E : Ex := .mul (.v .x) (.v .y)
  let φ := evTS S hp (asg (pr x y)) (3 * (n + 1 + 1))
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
  have hxv : ∀ i, i < n + 1 + 1 → S.eqv (φ.f (V .x i)) (x i) := fun i hi => ev_vv_s hp S (pr x y) (n + 1) .x i hi
  have hyv : ∀ i, i < n + 1 + 1 → S.eqv (φ.f (V .y i)) (y i) := fun i hi => ev_vv_s hp S (pr x y) (n + 1) .y i hi
  have hvy : ∀ i, i < n + 1 + 1 → S.eqv (φ.f (vsh B.K (V .y) i)) (vsh_s S y i) := fun i hi =>
    S.trans (hm_vsh_s S φ _ i) (by
      cases i with
      | zero => exact S.refl _
      | succ i => exact hyv i (Nat.lt_of_succ_lt hi))
  have eL : S.eqv (wmul_s hp S x (vsh_s S y) n) (φ.f (A n)) :=
    S.symm (S.trans (op_nat_s hp S B.F φ E W' hA n) (op_ext_s hp S E _ _ n (fun j i hi => by
      have hi' : i < n + 1 + 1 := Nat.lt_of_lt_of_le hi (Nat.le_succ _)
      cases j with
      | x => exact hxv i hi'
      | y => exact hvy i hi'
      | z => exact hvy i hi')))
  refine S.trans eL ?_
  rw [key n (Nat.lt_succ_of_lt (Nat.lt_succ_self n))]
  refine S.trans (hm_vsh_s S φ _ n) ?_
  cases n with
  | zero => exact S.refl _
  | succ n' =>
    show S.eqv (φ.f (C n')) (wmul_s hp S (Fw_s S hp x) y n')
    refine S.trans (op_nat_s hp S B.F φ E U hU n') (op_ext_s hp S E _ _ n' (fun j i hi => ?_))
    have hi2 : i < n' + 1 + 1 + 1 := Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
    cases j with
    | x =>
      show S.eqv (φ.f (Fx i)) (Fw_s S hp x i)
      exact S.trans (frob_nat_s S hp B.F φ (V .x) hFx i)
        (fw_ext_s S hp _ _ i (fun i' h' => hxv i' (Nat.lt_of_lt_of_le h' (Nat.succ_le_succ (Nat.le_trans hi (Nat.le_succ _))))))
    | y => exact hyv i hi2
    | z => exact hyv i hi2

end LibWittProjS

#print axioms LibWittProjS.proj_formula_s
