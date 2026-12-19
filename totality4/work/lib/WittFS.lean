/-
  lib/WittFS.lean — T46 shared library: the Witt Frobenius F over a commutative ring up to equivalence (lib/CReal's
  SRing), defined by evaluation from the universal ring as in lib/WittF.
    Fw_s S hp x       F x in W(S)
    fw_ext_s          (F x)_n depends only on x_0, …, x_(n+1) up to equivalence
    frob_nat_s        maps from rings with a Frobenius lift: φ(F Y) ≈ F(φ Y)
    fw_ghost_s        w_n(F x) ≈ w_(n+1)(x)
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittGhostInjS
import lib.WittF

namespace LibWittFS
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibWittExist
  LibCReal LibSRingEv LibWittSR LibWittGhostS LibWittF

variable {T : Type} (S : SRing T) {k : Nat} (hp : Prime1 (k + 1))

/-- **The Witt Frobenius up to equivalence.** -/
def Fw_s (x : Nat → T) (n : Nat) : T :=
  (evTS S hp (asg (pr x x)) (3 * (n + 1 + 1))).f
    (wc (tw hp (3 * (n + 1 + 1))).F (fun m => ghost (tw hp (3 * (n + 1 + 1))).K k (VV hp (n + 1) .x) (m + 1)) n)

theorem fw_ext_s (x y : Nat → T) (n : Nat) (h : ∀ i, i < n + 1 + 1 → S.eqv (x i) (y i)) :
    S.eqv (Fw_s S hp x n) (Fw_s S hp y n) :=
  ev_eq_s hp S (pr y y) (n + 1) (evTS S hp (asg (pr x x)) (3 * (n + 1 + 1)))
    (fun j i hi => S.trans (ev_vv_s hp S (pr x x) (n + 1) j i hi) (match j with
      | .x => h i hi
      | .y => h i hi
      | .z => h i hi)) _

/-- **Naturality of F up to equivalence.** -/
theorem frob_nat_s {R : Type} {K : CRing R} (F : FR k K) (φ : SHm K S) (Y : Nat → R)
    (hA : Adm F (fun m => ghost K k Y (m + 1))) (n : Nat) :
    S.eqv (φ.f (wc F (fun m => ghost K k Y (m + 1)) n)) (Fw_s S hp (fun i => φ.f (Y i)) n) := by
  let B := tw hp (3 * (n + 1 + 1))
  let ψ := evT hp K (asg (pr Y Y)) (3 * (n + 1 + 1))
  have h1 : ψ.f (wc B.F (fun m => ghost B.K k (VV hp (n + 1) .x) (m + 1)) n) = wc F (fun m => ghost K k Y (m + 1)) n := by
    refine wc_uniq F hp _ hA (fun i => ψ.f (wc B.F (fun m => ghost B.K k (VV hp (n + 1) .x) (m + 1)) i)) n (fun m hm => ?_) n
      (Nat.lt_succ_self n)
    rw [← hm_ghost ψ, wc_ghost B.F hp _ (adm_B hp n .x) m, hm_ghost]
    exact ghost_ext K k _ _ (m + 1) (fun i hi => ev_vv hp K (pr Y Y) (n + 1) .x i
      (Nat.lt_of_lt_of_le hi (Nat.succ_le_succ hm)))
  rw [← h1]
  exact ev_eq_s hp S (pr (fun i => φ.f (Y i)) (fun i => φ.f (Y i))) (n + 1) (shcomp φ ψ) (fun j i hi => by
    show S.eqv (φ.f (ψ.f (VV hp (n + 1) j i))) _
    rw [ev_vv hp K (pr Y Y) (n + 1) j i hi]
    cases j with
    | x => exact S.refl _
    | y => exact S.refl _
    | z => exact S.refl _) _

/-- **w_n(F x) ≈ w_(n+1)(x).** -/
theorem fw_ghost_s (x : Nat → T) (n : Nat) : S.eqv (ghostS S k (Fw_s S hp x) n) (ghostS S k x (n + 1)) := by
  let B := tw hp (3 * (n + 1 + 1))
  let φ := evTS S hp (asg (pr x x)) (3 * (n + 1 + 1))
  let C := wc B.F (fun m => ghost B.K k (VV hp (n + 1) .x) (m + 1))
  have hx : ∀ i, i < n + 1 + 1 → S.eqv (φ.f (VV hp (n + 1) .x i)) (x i) := fun i hi => ev_vv_s hp S (pr x x) (n + 1) .x i hi
  have e : ∀ i, i < n + 1 → S.eqv (Fw_s S hp x i) (φ.f (C i)) := fun i hi =>
    S.symm (S.trans (frob_nat_s S hp B.F φ _ (adm_B hp n .x) i)
      (fw_ext_s S hp _ _ i (fun i' h' => hx i' (Nat.lt_of_lt_of_le h' (Nat.succ_le_succ hi)))))
  refine S.trans (ghostS_congr S k _ _ n e) (S.trans (S.symm (ghost_shm S φ k _ n)) ?_)
  rw [wc_ghost B.F hp _ (adm_B hp n .x) n]
  exact S.trans (ghost_shm S φ k _ (n + 1)) (ghostS_congr S k _ _ (n + 1) (fun i hi => hx i hi))

end LibWittFS

#print axioms LibWittFS.Fw_s
#print axioms LibWittFS.fw_ext_s
#print axioms LibWittFS.frob_nat_s
#print axioms LibWittFS.fw_ghost_s
