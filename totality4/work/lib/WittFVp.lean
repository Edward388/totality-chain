/-
  lib/WittFVp.lean — T46 shared library: F V = p on Witt vectors over an arbitrary commutative ring (lib/WittF).
    exN m             the expression 1 + 1 + … + 1 (m times), evaluating to castN m
    pW L x            p · x = opW of (1 + … + 1) · x
    fw_vsh            F(V x) = p · x
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittF

namespace LibWittFVp
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibWittExist
  LibFrobLift LibWittTeich LibWittF

/-- 1 + 1 + … + 1. -/
def exN : Nat → Ex
  | 0 => .zero
  | m + 1 => .add .one (exN m)

theorem evE_exN {R : Type} (K : CRing R) (ρ : V3 → R) : ∀ m, evE K ρ (exN m) = castN K m
  | 0 => rfl
  | m + 1 => congrArg (K.add K.one) (evE_exN K ρ m)

variable {k : Nat} (hp : Prime1 (k + 1))

section Op
variable {S : Type} (L : CRing S)

/-- p · x. -/
def pW (x : Nat → S) : Nat → S := opW hp L (.mul (exN (k + 2)) (.v .x)) (pr x x)

/-- **F V = p.** -/
theorem fw_vsh (x : Nat → S) (n : Nat) : Fw hp L (vsh L x) n = pW hp L x n := by
  let B := tw hp (3 * (n + 1 + 1))
  let V := VV hp (n + 1)
  let E : Ex := .mul (exN (k + 2)) (.v .x)
  let φ := evT hp L (asg (pr x x)) (3 * (n + 1 + 1))
  let Y := vsh B.K (V .x)
  have hY : ∀ i, B.F.σ.f (Y i) = pw B.K (Y i) (k + 2) := fun i => by
    cases i with
    | zero => show B.F.σ.f B.K.zero = _; rw [B.F.σ.zero]; exact (zero_pw _ (k + 1)).symm
    | succ i => exact sig_vr hp _ _
  have hT : Adm B.F (fun m => ghost B.K k Y (m + 1)) := adm_shift B.F Y hY
  have hA : Adm B.F (Ph B.K k E V) := adm_vv hp (n + 1) E
  have hx : ∀ i, i < n + 1 + 1 → φ.f (V .x i) = x i := fun i hi => ev_vv hp L (pr x x) (n + 1) .x i hi
  have core : wc B.F (fun m => ghost B.K k Y (m + 1)) n = wc B.F (Ph B.K k E V) n := by
    refine wc_uniq B.F hp _ hA _ n (fun m _ => ?_) n (Nat.lt_succ_self n)
    rw [wc_ghost B.F hp _ hT m]
    show ghost B.K k Y (m + 1) = B.K.mul (evE B.K _ (exN (k + 2))) (ghost B.K k (V .x) m)
    rw [evE_exN, ghost_vsh]
  have e1 : Fw hp L (vsh L x) n = φ.f (wc B.F (fun m => ghost B.K k Y (m + 1)) n) := by
    rw [frob_nat hp L B.F φ Y hT n]
    exact fw_ext hp L _ _ n (fun i hi => by
      rw [hm_vsh φ]
      cases i with
      | zero => rfl
      | succ i => exact (hx i (Nat.lt_of_succ_lt hi)).symm)
  rw [e1, core, op_nat hp L B.F φ E V hA n]
  exact op_ext hp L E _ _ n (fun j i hi => by
    show φ.f (V j i) = pr x x j i
    rw [ev_vv hp L (pr x x) (n + 1) j i (Nat.lt_of_lt_of_le hi (Nat.le_succ _))])

end Op
end LibWittFVp

#print axioms LibWittFVp.exN
#print axioms LibWittFVp.evE_exN
#print axioms LibWittFVp.pW
#print axioms LibWittFVp.fw_vsh
