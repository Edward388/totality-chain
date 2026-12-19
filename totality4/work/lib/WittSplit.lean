/-
  lib/WittSplit.lean — T46 shared library: every Witt vector is x = [x_0] + V(x_1, x_2, …), over an arbitrary
  commutative ring and over a commutative ring up to equivalence.
    shf x               (x_1, x_2, …)
    ghost_split         w_n(x) = w_n([x_0]) + w_n(V(shf x))
    split_w             x_n = ([x_0] + V(shf x))_n            (any commutative ring)
    split_s             x_n ≈ ([x_0] + V(shf x))_n            (rings up to equivalence)
  Proved in the universal ring Z[X_i, Y_i, Z_i] and carried over by evaluation.  Here p = k + 2 is prime.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittPS

namespace LibWittSplit
open DetChain LibRing LibSum LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibCReal
  LibSRingEv LibWittSR LibWittMapS LibWittVshS LibWittTeich LibWittExist

def shf {A : Type} (x : Nat → A) (i : Nat) : A := x (i + 1)

section G
variable {R : Type} (K : CRing R) (k : Nat)

/-- **w_n(x) = w_n([x_0]) + w_n(V(shf x)).** -/
theorem ghost_split (x : Nat → R) (n : Nat) :
    ghost K k x n = K.add (ghost K k (teich K (x 0)) n) (ghost K k (vsh K (shf x)) n) := by
  unfold ghost
  refine Eq.trans ?_ (sum_add (toSemi K) _ _ _)
  refine sum_ext (toSemi K) _ _ (fun i => ?_) _
  cases i with
  | zero =>
    show _ = K.add _ (K.mul (pw K (castN K (k + 2)) 0) (pw K K.zero (Nat.pow (k + 2) (n - 0))))
    rw [pw_zero_pos K _ (pow_pos' k _)]
    show _ = K.add (K.mul _ (pw K (x 0) _)) _
    generalize K.mul (pw K (castN K (k + 2)) 0) (pw K (x 0) (Nat.pow (k + 2) (n - 0))) = u; lib_ring
  | succ i =>
    show _ = K.add (K.mul (pw K (castN K (k + 2)) (i + 1)) (pw K K.zero (Nat.pow (k + 2) (n - (i + 1))))) _
    rw [pw_zero_pos K _ (pow_pos' k _)]
    show _ = K.add _ (K.mul _ (pw K (x (i + 1)) _))
    generalize K.mul (pw K (castN K (k + 2)) (i + 1)) (pw K (x (i + 1)) (Nat.pow (k + 2) (n - (i + 1)))) = u; lib_ring

end G

variable {k : Nat} (hp : Prime1 (k + 1))

/-- The pair ([X_0], V(shf X)) in the universal ring. -/
def spl {R : Type} (K : CRing R) (x : Nat → R) : V3 → Nat → R
  | .x => teich K (x 0)
  | .y => vsh K (shf x)
  | .z => vsh K (shf x)

theorem spl_sig (n : Nat) : ∀ j i, (tw hp (3 * (n + 1))).F.σ.f (spl (tw hp (3 * (n + 1))).K (VV hp n .x) j i)
    = pw (tw hp (3 * (n + 1))).K (spl (tw hp (3 * (n + 1))).K (VV hp n .x) j i) (k + 2) := by
  have hv : ∀ i, (tw hp (3 * (n + 1))).F.σ.f (vsh (tw hp (3 * (n + 1))).K (shf (VV hp n .x)) i)
      = pw (tw hp (3 * (n + 1))).K (vsh (tw hp (3 * (n + 1))).K (shf (VV hp n .x)) i) (k + 2) := fun i => by
    cases i with
    | zero => show (tw hp (3 * (n + 1))).F.σ.f (tw hp (3 * (n + 1))).K.zero = _; rw [(tw hp (3 * (n + 1))).F.σ.zero]
              exact (zero_pw _ (k + 1)).symm
    | succ i => exact sig_vr hp _ _
  intro j i
  cases j with
  | x => exact sig_teich hp n .x i
  | y => exact hv i
  | z => exact hv i

/-- The universal identity X = [X_0] + V(shf X), coordinates below n + 1. -/
theorem split_univ (n : Nat) (i : Nat) (hi : i < n + 1) :
    VV hp n .x i = wc (tw hp (3 * (n + 1))).F (Ph (tw hp (3 * (n + 1))).K k (.add (.v .x) (.v .y))
      (spl (tw hp (3 * (n + 1))).K (VV hp n .x))) i :=
  wc_uniq (tw hp (3 * (n + 1))).F hp _ (adm_ph _ _ (spl_sig hp n) _) (VV hp n .x) n
    (fun m _ => ghost_split _ k _ m) i hi

section W
variable {S : Type} (L : CRing S)

/-- **x = [x_0] + V(x_1, x_2, …).** -/
theorem split_w (x : Nat → S) (n : Nat) : x n = wadd hp L (teich L (x 0)) (vsh L (shf x)) n := by
  let B := tw hp (3 * (n + 1))
  let φ := evT hp L (asg (pr x x)) (3 * (n + 1))
  have hx : ∀ i, i < n + 1 → φ.f (VV hp n .x i) = x i := fun i hi => ev_vv hp L (pr x x) n .x i hi
  rw [← hx n (Nat.lt_succ_self n), split_univ hp n n (Nat.lt_succ_self n),
    op_nat hp L B.F φ _ _ (adm_ph _ _ (spl_sig hp n) _) n]
  refine op_ext hp L _ _ _ n (fun j i hi => ?_)
  cases j with
  | x =>
    show φ.f (teich B.K (VV hp n .x 0) i) = teich L (x 0) i
    rw [hm_teich φ, hx 0 (Nat.zero_lt_succ _)]
  | y =>
    show φ.f (vsh B.K (shf (VV hp n .x)) i) = vsh L (shf x) i
    rw [hm_vsh φ]
    cases i with
    | zero => rfl
    | succ i => exact hx (i + 1) hi
  | z =>
    show φ.f (vsh B.K (shf (VV hp n .x)) i) = vsh L (shf x) i
    rw [hm_vsh φ]
    cases i with
    | zero => rfl
    | succ i => exact hx (i + 1) hi

end W

section SR
variable {T : Type} (S : SRing T)

/-- **x ≈ [x_0] + V(x_1, x_2, …) up to equivalence.** -/
theorem split_s (x : Nat → T) (n : Nat) : S.eqv (x n) (wadd_s hp S (teich_s S (x 0)) (vsh_s S (shf x)) n) := by
  let B := tw hp (3 * (n + 1))
  let φ := evTS S hp (asg (pr x x)) (3 * (n + 1))
  have hx : ∀ i, i < n + 1 → S.eqv (φ.f (VV hp n .x i)) (x i) := fun i hi => ev_vv_s hp S (pr x x) n .x i hi
  refine S.trans (S.symm (hx n (Nat.lt_succ_self n))) ?_
  rw [split_univ hp n n (Nat.lt_succ_self n)]
  refine S.trans (op_nat_s hp S B.F φ _ _ (adm_ph _ _ (spl_sig hp n) _) n) (op_ext_s hp S _ _ _ n (fun j i hi => ?_))
  cases j with
  | x => exact S.trans (hm_teich_s S φ _ i) (by
      cases i with
      | zero => exact hx 0 (Nat.zero_lt_succ _)
      | succ i => exact S.refl _)
  | y => exact S.trans (hm_vsh_s S φ _ i) (by
      cases i with
      | zero => exact S.refl _
      | succ i => exact hx (i + 1) hi)
  | z => exact S.trans (hm_vsh_s S φ _ i) (by
      cases i with
      | zero => exact S.refl _
      | succ i => exact hx (i + 1) hi)

end SR
end LibWittSplit

#print axioms LibWittSplit.shf
#print axioms LibWittSplit.ghost_split
#print axioms LibWittSplit.spl
#print axioms LibWittSplit.spl_sig
#print axioms LibWittSplit.split_univ
#print axioms LibWittSplit.split_w
#print axioms LibWittSplit.split_s
