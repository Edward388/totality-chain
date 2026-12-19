/-
  lib/WittGhostTS.lean — T46 shared library: ghost components of Teichmuller vectors and of p · x over a commutative
  ring up to equivalence (lib/WittGhostS), by evaluation from the universal ring.
    ghost_teich_s     w_n([a]) ≈ a^(p^n)
    ghost_pW_s        w_n(p · x) ≈ p · w_n(x)
    ghost_one_s       w_n(1) ≈ 1
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittEll

namespace LibWittGhostTS
open DetChain LibRing LibZp LibRingHm LibFrobTower LibWittFun LibWittAny LibWittVT LibCReal LibSRingEv LibWittSR LibWittMapS
  LibWittGhostS LibWittPS LibWittFrobS LibWittEll LibWittFVp LibWittZero

variable {T : Type} (S : SRing T) {k : Nat} (hp : Prime1 (k + 1))

include hp in
/-- **w_n([a]) ≈ a^(p^n).** -/
theorem ghost_teich_s (a : T) (n : Nat) : S.eqv (ghostS S k (teich_s S a) n) (pwS S a (Nat.pow (k + 2) n)) := by
  let φ := evTS S hp (v2 a a) 1
  let x := vr hp 1 0
  have hx : S.eqv (φ.f x) a := evTS_vr S hp (v2 a a) 1 0 (Nat.zero_lt_succ _)
  refine S.trans (ghostS_congr S k _ (fun i => φ.f (teich (tw hp 1).K x i)) n (fun i _ =>
    S.symm (S.trans (hm_teich_s S φ x i) (teich_congr hx i)))) ?_
  refine S.trans (S.symm (ghost_shm S φ k _ n)) ?_
  rw [ghost_teich]
  exact S.trans (shm_pw S φ _ _) (pwS_congr S hx _)
where
  teich_congr {b c : T} (h : S.eqv b c) : ∀ i, S.eqv (teich_s S b i) (teich_s S c i)
    | 0 => h
    | _ + 1 => S.refl _

include hp in
theorem ghost_one_s (n : Nat) : S.eqv (ghostS S k (wone_s S) n) S.one :=
  S.trans (ghostS_congr S k _ _ n (fun i _ => by rw [wone_teich]; exact S.refl _))
    (S.trans (ghost_teich_s S hp S.one n) (pwS_one S _))

theorem natS_evE (ρ : V3 → T) : ∀ m, S.eqv (evES S ρ (exN m)) (natS S m)
  | 0 => S.refl _
  | m + 1 => S.add_congr (S.refl _) (natS_evE ρ m)

/-- **w_n(p · x) ≈ p · w_n(x).** -/
theorem ghost_pW_s (x : Nat → T) (n : Nat) :
    S.eqv (ghostS S k (pW_s S hp x) n) (S.mul (natS S (k + 2)) (ghostS S k x n)) :=
  S.trans (ghost_opS S hp _ _ n) (S.mul_congr (natS_evE S _ _) (S.refl _))

end LibWittGhostTS

#print axioms LibWittGhostTS.ghost_teich_s
#print axioms LibWittGhostTS.ghost_one_s
#print axioms LibWittGhostTS.natS_evE
#print axioms LibWittGhostTS.ghost_pW_s
