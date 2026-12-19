/-
  lib/WittFVS.lean — T46 shared library: F V = p on Witt vectors over a commutative ring up to equivalence
  (lib/WittFS, lib/WittPS).
    fw_vsh_s          F(V x) ≈ p · x
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittFrobPS

namespace LibWittFVS
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibWittExist
  LibCReal LibSRingEv LibWittSR LibWittGhostS LibWittF LibWittFS LibWittVshS LibWittPS LibWittFVp

variable {T : Type} (S : SRing T) {k : Nat} (hp : Prime1 (k + 1))

/-- **F V ≈ p.** -/
theorem fw_vsh_s (x : Nat → T) (n : Nat) : S.eqv (Fw_s S hp (vsh_s S x) n) (pW_s S hp x n) := by
  let B := tw hp (3 * (n + 1 + 1))
  let V := VV hp (n + 1)
  let E : Ex := .mul (exN (k + 2)) (.v .x)
  let φ := evTS S hp (asg (pr x x)) (3 * (n + 1 + 1))
  let Y := vsh B.K (V .x)
  have hY : ∀ i, B.F.σ.f (Y i) = pw B.K (Y i) (k + 2) := fun i => by
    cases i with
    | zero => show B.F.σ.f B.K.zero = _; rw [B.F.σ.zero]; exact (zero_pw _ (k + 1)).symm
    | succ i => exact sig_vr hp _ _
  have hT : Adm B.F (fun m => ghost B.K k Y (m + 1)) := adm_shift B.F Y hY
  have hA : Adm B.F (Ph B.K k E V) := adm_vv hp (n + 1) E
  have hx : ∀ i, i < n + 1 + 1 → S.eqv (φ.f (V .x i)) (x i) := fun i hi => ev_vv_s hp S (pr x x) (n + 1) .x i hi
  have core : wc B.F (fun m => ghost B.K k Y (m + 1)) n = wc B.F (Ph B.K k E V) n := by
    refine wc_uniq B.F hp _ hA _ n (fun m _ => ?_) n (Nat.lt_succ_self n)
    rw [wc_ghost B.F hp _ hT m]
    show ghost B.K k Y (m + 1) = B.K.mul (evE B.K _ (exN (k + 2))) (ghost B.K k (V .x) m)
    rw [evE_exN, ghost_vsh]
  have e1 : S.eqv (Fw_s S hp (vsh_s S x) n) (φ.f (wc B.F (fun m => ghost B.K k Y (m + 1)) n)) :=
    S.symm (S.trans (frob_nat_s S hp B.F φ Y hT n) (fw_ext_s S hp _ _ n (fun i hi => S.trans (hm_vsh_s S φ _ i) (by
      cases i with
      | zero => exact S.refl _
      | succ i => exact hx i (Nat.lt_of_succ_lt hi)))))
  refine S.trans e1 ?_
  rw [core]
  exact S.trans (op_nat_s hp S B.F φ E V hA n) (op_ext_s hp S E _ _ n (fun j i hi =>
    ev_vv_s hp S (pr x x) (n + 1) j i (Nat.lt_of_lt_of_le hi (Nat.le_succ _))))

end LibWittFVS

#print axioms LibWittFVS.fw_vsh_s
