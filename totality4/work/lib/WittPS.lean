/-
  lib/WittPS.lean — T46 shared library: p · x on Witt vectors over a commutative ring up to equivalence with p ≈ 0
  is (0, x_0^p, x_1^p, …) (so p · 1 ≈ V 1 = (0, 1, 0, …)).
    pW_s S x          p · x = the Witt operation of (1 + … + 1) · x in W(S)
    pW_charp_s        p · x ≈ V(x^p) coordinatewise when p ≈ 0
  Proved in the universal ring Z[X_i, Y_i, Z_i] with ghost congruences (lib/WittFrobP.ghost_cong) and carried over by
  evaluation.  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittFrobS
import lib.WittVshS
import lib.WittFrobP

namespace LibWittPS
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibCReal
  LibSRingEv LibWittSR LibWittGhostS LibWittVshS LibWittFVp LibWittFrobP LibFrobLift

variable {T : Type} (S : SRing T) {k : Nat} (hp : Prime1 (k + 1))

/-- p · x in W(S). -/
def pW_s (x : Nat → T) : Nat → T := opS hp S (.mul (exN (k + 2)) (.v .x)) (pr x x)

/-- **p · x ≈ (0, x_0^p, x_1^p, …) when p ≈ 0.** -/
theorem pW_charp_s (hc : S.eqv (natS S (k + 2)) S.zero) (x : Nat → T) (n : Nat) :
    S.eqv (pW_s S hp x n) (vsh_s S (fun i => pwS S (x i) (k + 2)) n) := by
  let B := tw hp (3 * (n + 1 + 1))
  let V := VV hp (n + 1)
  let E : Ex := .mul (exN (k + 2)) (.v .x)
  let φ := evTS S hp (asg (pr x x)) (3 * (n + 1 + 1))
  let y : Nat → B.T := fun i => pw B.K (vsh B.K (V .x) i) (k + 2)
  have hA : Adm B.F (Ph B.K k E V) := adm_vv hp (n + 1) E
  let A := wc B.F (Ph B.K k E V)
  have hg : ∀ m, m < n + 1 → Div B.K (castN B.K (k + 2)) (m + 1) (sub B.K (ghost B.K k A m) (ghost B.K k y m)) := fun m _ =>
    ⟨V .x m, by
      rw [wc_ghost B.F hp _ hA m]
      show sub B.K (B.K.mul (evE B.K _ (exN (k + 2))) (ghost B.K k (V .x) m)) (ghost B.K k y m) = _
      rw [evE_exN]
      have e := ghost_succ B.K k (vsh B.K (V .x)) m
      rw [ghost_vsh] at e
      have e2 : ghost B.K k y m = sub B.K (B.K.mul (castN B.K (k + 2)) (ghost B.K k (V .x) m))
          (B.K.mul (pw B.K (castN B.K (k + 2)) (m + 1)) (V .x m)) := by
        rw [e]
        show _ = sub B.K (B.K.add (ghost B.K k y m) (B.K.mul (pw B.K (castN B.K (k + 2)) (m + 1)) (V .x m)))
          (B.K.mul (pw B.K (castN B.K (k + 2)) (m + 1)) (V .x m))
        generalize ghost B.K k y m = u; generalize B.K.mul (pw B.K (castN B.K (k + 2)) (m + 1)) (V .x m) = w
        unfold sub; lib_ring
      rw [e2]; unfold sub; lib_ring⟩
  obtain ⟨t, ht⟩ := ghost_cong B.K k hp (fr_nzd B.F) A y (n + 1) hg n (Nat.lt_succ_self n)
  have hx : ∀ i, i < n + 1 + 1 → S.eqv (φ.f (V .x i)) (x i) := fun i hi => ev_vv_s hp S (pr x x) (n + 1) .x i hi
  have e1 : S.eqv (pW_s S hp x n) (φ.f (A n)) :=
    S.symm (S.trans (op_nat_s hp S B.F φ E V hA n)
      (op_ext_s hp S E _ _ n (fun j i hi => ev_vv_s hp S (pr x x) (n + 1) j i (Nat.lt_of_lt_of_le hi (Nat.le_succ _)))))
  have e2 : A n = B.K.add (sub B.K (A n) (y n)) (y n) := by unfold sub; lib_ring
  refine S.trans e1 ?_
  rw [e2, ht]
  refine S.trans (φ.add _ _) (S.trans (S.add_congr (S.trans (φ.mul _ _) (S.trans (S.mul_congr
    (S.trans (shm_pw S φ _ 1) (pwS_congr S (S.trans (shm_castN S φ (k + 2)) hc) 1)) (S.refl _))
    (S.trans (S.mul_congr (mul_zero_s S _) (S.refl _)) (zero_mul_s S _)))) (S.refl _)) (S.trans (S.zero_add _) ?_))
  refine S.trans (shm_pw S φ _ _) (S.trans (pwS_congr S (hm_vsh_s S φ (V .x) n) _) ?_)
  cases n with
  | zero => exact mul_zero_s S _
  | succ n' => exact pwS_congr S (hx n' (show n' < n' + 1 + 1 + 1 from Nat.lt_of_lt_of_le (Nat.lt_succ_self n') (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))) _

end LibWittPS

#print axioms LibWittPS.pW_s
#print axioms LibWittPS.pW_charp_s
