/-
  lib/WittVshS.lean — T46 shared library: the Verschiebung V x = (0, x_0, x_1, …) on Witt vectors over a commutative ring
  up to equivalence (lib/WittSR).
    vsh_s, hm_vsh_s     V, and maps that respect the operations send V x to V of the image
    vsh_congr_s         V respects the equivalence
    vsh_add_s           V(x + y) ≈ V x + V y
  Proved in the universal ring Z[X_i, Y_i, Z_i], where p is not a zero divisor (lib/WittOps), and carried over by
  evaluation.  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittMapS

namespace LibWittVshS
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibCReal LibSRingEv
  LibWittSR LibWittTeich

variable {T : Type} (S : SRing T)

def vsh_s (x : Nat → T) : Nat → T
  | 0 => S.zero
  | i + 1 => x i

theorem hm_vsh_s {R : Type} {K : CRing R} (φ : SHm K S) (x : Nat → R) : ∀ i, S.eqv (φ.f (vsh K x i)) (vsh_s S (fun j => φ.f (x j)) i)
  | 0 => φ.zero
  | _ + 1 => S.refl _

theorem vsh_congr_s (x y : Nat → T) (h : ∀ i, S.eqv (x i) (y i)) : ∀ i, S.eqv (vsh_s S x i) (vsh_s S y i)
  | 0 => S.refl _
  | i + 1 => h i

variable {k : Nat} (hp : Prime1 (k + 1))

/-- **V(x + y) ≈ V x + V y.** -/
theorem vsh_add_s (x y : Nat → T) (n : Nat) : S.eqv (vsh_s S (wadd_s hp S x y) n) (wadd_s hp S (vsh_s S x) (vsh_s S y) n) := by
  let B := tw hp (3 * (n + 1))
  let Y : V3 → Nat → T := pr x y
  let φ := evTS S hp (asg Y) (3 * (n + 1))
  let VS : V3 → Nat → B.T := fun j => vsh B.K (VV hp n j)
  have hV : ∀ j i, B.F.σ.f (VS j i) = pw B.K (VS j i) (k + 2) := fun j i => by
    cases i with
    | zero => show B.F.σ.f B.K.zero = _; rw [B.F.σ.zero]; exact (zero_pw _ (k + 1)).symm
    | succ i => exact sig_vr hp _ _
  have hA : Adm B.F (Ph B.K k (.add (.v .x) (.v .y)) (VV hp n)) := adm_ph B.F _ (fun _ _ => sig_vr hp _ _) _
  have hB : Adm B.F (Ph B.K k (.add (.v .x) (.v .y)) VS) := adm_ph B.F VS hV _
  let A := wc B.F (Ph B.K k (.add (.v .x) (.v .y)) (VV hp n))
  let C := wc B.F (Ph B.K k (.add (.v .x) (.v .y)) VS)
  have key : vsh B.K A n = C n :=
    LibWittOps.vsh_add_w B.K k (fr_nzd B.F) n (VV hp n .x) (VV hp n .y) A C
      (fun m' _ => (wc_ghost B.F hp _ hA m').trans rfl) (fun m' _ => (wc_ghost B.F hp _ hB m').trans rfl) n
      (Nat.lt_succ_of_lt (Nat.lt_succ_self n))
  have hvv : ∀ j i, i < n + 1 → S.eqv (φ.f (VV hp n j i)) (Y j i) := fun j i hi => ev_vv_s hp S Y n j i hi
  have hAe : ∀ i, i < n + 1 → S.eqv (φ.f (A i)) (wadd_s hp S x y i) := fun i hi =>
    S.trans (op_nat_s hp S B.F φ _ (VV hp n) hA i) (op_ext_s hp S _ _ _ i (fun j i' h' => hvv j i' (Nat.lt_of_lt_of_le h' hi)))
  have hCe : S.eqv (φ.f (C n)) (wadd_s hp S (vsh_s S x) (vsh_s S y) n) := by
    refine S.trans (op_nat_s hp S B.F φ _ VS hB n) (op_ext_s hp S _ _ _ n (fun j i hi => ?_))
    show S.eqv (φ.f (vsh B.K (VV hp n j) i)) _
    refine S.trans (hm_vsh_s S φ _ i) ?_
    cases i with
    | zero => cases j with
      | x => exact S.refl _
      | y => exact S.refl _
      | z => exact S.refl _
    | succ i =>
      refine S.trans (hvv j i (Nat.lt_of_succ_lt hi)) ?_
      cases j with
      | x => exact S.refl _
      | y => exact S.refl _
      | z => exact S.refl _
  refine S.trans ?_ hCe
  rw [← key]
  refine S.symm (S.trans (hm_vsh_s S φ A n) ?_)
  cases n with
  | zero => exact S.refl _
  | succ n' => exact hAe n' (Nat.lt_succ_of_lt (Nat.lt_succ_self n'))

end LibWittVshS

#print axioms LibWittVshS.vsh_s
#print axioms LibWittVshS.hm_vsh_s
#print axioms LibWittVshS.vsh_congr_s
#print axioms LibWittVshS.vsh_add_s
