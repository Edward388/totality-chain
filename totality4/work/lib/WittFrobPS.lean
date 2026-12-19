/-
  lib/WittFrobPS.lean — T46 shared library: over a commutative ring up to equivalence with p ≈ 0 the Witt Frobenius is
  the coordinatewise p-th power, (F x)_n ≈ x_n^p, so F agrees with φ of lib/WittFrobS (lib/WittFS, lib/WittFrobP).
    fw_charp_s        (F x)_n ≈ x_n^p
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittFOpS
import lib.WittFrobP

namespace LibWittFrobPS
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibWittExist
  LibCReal LibSRingEv LibWittSR LibWittGhostS LibWittF LibWittFS LibWittFrobP LibFrobLift

variable {T : Type} (S : SRing T) {k : Nat} (hp : Prime1 (k + 1))

/-- **(F x)_n ≈ x_n^p when p ≈ 0.** -/
theorem fw_charp_s (hc : S.eqv (natS S (k + 2)) S.zero) (x : Nat → T) (n : Nat) :
    S.eqv (Fw_s S hp x n) (pwS S (x n) (k + 2)) := by
  let B := tw hp (3 * (n + 1 + 1))
  let V := VV hp (n + 1)
  let φ := evTS S hp (asg (pr x x)) (3 * (n + 1 + 1))
  have hFx : Adm B.F (fun m => ghost B.K k (V .x) (m + 1)) := adm_B hp n .x
  let Fx := wc B.F (fun m => ghost B.K k (V .x) (m + 1))
  let y : Nat → B.T := fun i => pw B.K (V .x i) (k + 2)
  have hx : ∀ i, i < n + 1 + 1 → S.eqv (φ.f (V .x i)) (x i) := fun i hi => ev_vv_s hp S (pr x x) (n + 1) .x i hi
  have hg : ∀ m, m < n + 1 → Div B.K (castN B.K (k + 2)) (m + 1) (sub B.K (ghost B.K k Fx m) (ghost B.K k y m)) := fun m _ =>
    ⟨V .x (m + 1), by
      rw [wc_ghost B.F hp _ hFx m, ghost_succ]
      show sub B.K (B.K.add (ghost B.K k y m) _) (ghost B.K k y m) = _
      generalize ghost B.K k y m = u; unfold sub; lib_ring⟩
  obtain ⟨t, ht⟩ := ghost_cong B.K k hp (fr_nzd B.F) Fx y (n + 1) hg n (Nat.lt_succ_self n)
  have e1 : S.eqv (Fw_s S hp x n) (φ.f (Fx n)) :=
    S.symm (S.trans (frob_nat_s S hp B.F φ (V .x) hFx n) (fw_ext_s S hp _ _ n (fun i hi => hx i hi)))
  have e2 : Fx n = B.K.add (sub B.K (Fx n) (y n)) (y n) := by unfold sub; lib_ring
  refine S.trans e1 ?_
  rw [e2, ht]
  refine S.trans (φ.add _ _) (S.trans (S.add_congr (S.trans (φ.mul _ _) (S.trans (S.mul_congr
    (S.trans (shm_pw S φ _ 1) (pwS_congr S (S.trans (shm_castN S φ (k + 2)) hc) 1)) (S.refl _))
    (S.trans (S.mul_congr (mul_zero_s S _) (S.refl _)) (zero_mul_s S _)))) (S.refl _)) (S.trans (S.zero_add _) ?_))
  exact S.trans (shm_pw S φ _ _) (pwS_congr S (hx n (Nat.lt_succ_of_lt (Nat.lt_succ_self n))) _)

end LibWittFrobPS

#print axioms LibWittFrobPS.fw_charp_s
