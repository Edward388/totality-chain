/-
  lib/WittMapS.lean — T46 shared library: maps between commutative rings up to equivalence (lib/CReal's SRing) and the
  Witt vectors of lib/WittSR.
    SSHm S S'       maps that respect the equivalence and the ring operations up to the equivalence
    sshcomp         such a map after an SHm (lib/SRingEv)
    op_map_s        applied to every coordinate, it commutes with every Witt operation (e.g. the Frobenius of a perfect
                    ring of characteristic p given as an SRing)
    map_add_s, map_mul_s, map_neg_s
    teich_s, hm_teich_s, teich_mul_s      Teichmueller vectors: [a]·[b] ≈ [a b]
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittSR
import lib.WittTeich

namespace LibWittMapS
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibCReal LibSRingEv
  LibWittSR LibWittTeich

/-- Maps of SRings. -/
structure SSHm {T U : Type} (S : SRing T) (S' : SRing U) where
  f : T → U
  congr : ∀ {a b}, S.eqv a b → S'.eqv (f a) (f b)
  add : ∀ a b, S'.eqv (f (S.add a b)) (S'.add (f a) (f b))
  mul : ∀ a b, S'.eqv (f (S.mul a b)) (S'.mul (f a) (f b))
  one : S'.eqv (f S.one) S'.one
  zero : S'.eqv (f S.zero) S'.zero

def sshcomp {R T U : Type} {K : CRing R} {S : SRing T} {S' : SRing U} (ψ : SSHm S S') (φ : SHm K S) : SHm K S' where
  f a := ψ.f (φ.f a)
  add a b := S'.trans (ψ.congr (φ.add a b)) (ψ.add _ _)
  mul a b := S'.trans (ψ.congr (φ.mul a b)) (ψ.mul _ _)
  one := S'.trans (ψ.congr φ.one) ψ.one
  zero := S'.trans (ψ.congr φ.zero) ψ.zero

variable {k : Nat} (hp : Prime1 (k + 1)) {T U : Type} (S : SRing T) (S' : SRing U)

/-- **A map of SRings applied coordinatewise commutes with the Witt operations.** -/
theorem op_hm_s (ψ : SSHm S S') (E : Ex) (X : V3 → Nat → T) (n : Nat) :
    S'.eqv (ψ.f (opS hp S E X n)) (opS hp S' E (fun j i => ψ.f (X j i)) n) :=
  ev_eq_s hp S' (fun j i => ψ.f (X j i)) n (sshcomp ψ (evTS S hp (asg X) (3 * (n + 1))))
    (fun j i hi => ψ.congr (ev_vv_s hp S X n j i hi)) _

theorem op_map_s (ψ : SSHm S S') (E : Ex) (a b : Nat → T) (n : Nat) :
    S'.eqv (ψ.f (opS hp S E (pr a b) n)) (opS hp S' E (pr (fun i => ψ.f (a i)) (fun i => ψ.f (b i))) n) :=
  S'.trans (op_hm_s hp S S' ψ E _ n) (op_ext_s hp S' E _ _ n (fun j _ _ => match j with
    | .x => S'.refl _
    | .y => S'.refl _
    | .z => S'.refl _))

theorem map_add_s (ψ : SSHm S S') (a b : Nat → T) (n : Nat) :
    S'.eqv (ψ.f (wadd_s hp S a b n)) (wadd_s hp S' (fun i => ψ.f (a i)) (fun i => ψ.f (b i)) n) := op_map_s hp S S' ψ _ a b n

theorem map_mul_s (ψ : SSHm S S') (a b : Nat → T) (n : Nat) :
    S'.eqv (ψ.f (wmul_s hp S a b n)) (wmul_s hp S' (fun i => ψ.f (a i)) (fun i => ψ.f (b i)) n) := op_map_s hp S S' ψ _ a b n

theorem map_neg_s (ψ : SSHm S S') (a : Nat → T) (n : Nat) :
    S'.eqv (ψ.f (wneg_s hp S a n)) (wneg_s hp S' (fun i => ψ.f (a i)) n) := op_map_s hp S S' ψ _ a a n

/-! ## Teichmueller vectors -/

def teich_s (a : T) : Nat → T
  | 0 => a
  | _ + 1 => S.zero

theorem hm_teich_s {R : Type} {K : CRing R} (φ : SHm K S) (a : R) : ∀ i, S.eqv (φ.f (teich K a i)) (teich_s S (φ.f a) i)
  | 0 => S.refl _
  | _ + 1 => φ.zero

/-- **[a]·[b] ≈ [a b] up to the equivalence.** -/
theorem teich_mul_s (a b : T) (n : Nat) : S.eqv (wmul_s hp S (teich_s S a) (teich_s S b) n) (teich_s S (S.mul a b) n) := by
  let B := tw hp (3 * (n + 1))
  let Y : V3 → Nat → T := pr (teich_s S a) (teich_s S b)
  let φ := evTS S hp (asg Y) (3 * (n + 1))
  let X : V3 → Nat → B.T := fun j => teich B.K (VV hp n j 0)
  have hX : ∀ j i, B.F.σ.f (X j i) = pw B.K (X j i) (k + 2) := fun j i => sig_teich hp n j i
  have hA : Adm B.F (Ph B.K k (.mul (.v .x) (.v .y)) X) := adm_ph B.F X hX _
  have hy0 : ∀ j, S.eqv (φ.f (VV hp n j 0)) (Y j 0) := fun j => ev_vv_s hp S Y n j 0 (Nat.zero_lt_succ n)
  have hxy : ∀ j i, i < n + 1 → S.eqv (φ.f (X j i)) (Y j i) := fun j i _ => by
    show S.eqv (φ.f (teich B.K (VV hp n j 0) i)) (Y j i)
    refine S.trans (hm_teich_s S φ _ i) ?_
    cases i with
    | zero => exact hy0 j
    | succ i => cases j with
      | x => exact S.refl _
      | y => exact S.refl _
      | z => exact S.refl _
  have hcoord : wc B.F (Ph B.K k (.mul (.v .x) (.v .y)) X) n = teich B.K (B.K.mul (VV hp n .x 0) (VV hp n .y 0)) n :=
    LibWittOps.teich_mul_w B.K k (fr_nzd B.F) n _ _ _
      (fun m _ => (wc_ghost B.F hp _ hA m).trans rfl) n (Nat.lt_succ_self n)
  have e1 : S.eqv (φ.f (wc B.F (Ph B.K k (.mul (.v .x) (.v .y)) X) n)) (wmul_s hp S (teich_s S a) (teich_s S b) n) :=
    S.trans (op_nat_s hp S B.F φ _ X hA n) (op_ext_s hp S _ _ _ n hxy)
  refine S.trans (S.symm e1) ?_
  rw [hcoord]
  refine S.trans (hm_teich_s S φ _ n) ?_
  cases n with
  | zero => exact S.trans (φ.mul _ _) (S.mul_congr (hy0 .x) (hy0 .y))
  | succ _ => exact S.refl _

end LibWittMapS

#print axioms LibWittMapS.sshcomp
#print axioms LibWittMapS.op_hm_s
#print axioms LibWittMapS.op_map_s
#print axioms LibWittMapS.map_add_s
#print axioms LibWittMapS.map_mul_s
#print axioms LibWittMapS.map_neg_s
#print axioms LibWittMapS.teich_s
#print axioms LibWittMapS.hm_teich_s
#print axioms LibWittMapS.teich_mul_s
