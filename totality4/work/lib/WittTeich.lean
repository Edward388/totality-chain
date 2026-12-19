/-
  lib/WittTeich.lean — T46 shared library: identities of Witt vectors over an arbitrary commutative ring that are not
  identities of ring expressions, proved in the universal ring Z[X_i, Y_i, Z_i] (where p is not a zero divisor,
  lib/FrobTower) and carried over by the evaluation homomorphism (lib/WittAny).
    hm_teich        a homomorphism sends the Teichmueller vector [a] to [phi a]
    hm_vsh          and the Verschiebung V x to V (phi x)
    teich_mul_any   [a]·[b] = [a b]   in W(R) for every commutative ring R
    teich_zero      [0] = 0,  teich_one  [1] = 1
    vsh_add_any     V(x + y) = V x + V y   in W(R) for every commutative ring R
  Earlier these needed p to be no zero divisor (lib/WittOps).  Here p = k + 2 is prime.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittAny
import lib.WittOps

namespace LibWittTeich
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT

section Hm
variable {R S : Type} {K : CRing R} {L : CRing S} (φ : Hm K L)

theorem hm_teich (a : R) : ∀ i, φ.f (teich K a i) = teich L (φ.f a) i
  | 0 => rfl
  | _ + 1 => φ.zero

theorem hm_vsh (x : Nat → R) : ∀ i, φ.f (vsh K x i) = vsh L (fun j => φ.f (x j)) i
  | 0 => φ.zero
  | _ + 1 => rfl

end Hm

variable {k : Nat} (hp : Prime1 (k + 1)) {S : Type} (L : CRing S)

/-! ## Teichmueller vectors -/

theorem sig_teich (n : Nat) (j : V3) : ∀ i, (tw hp (3 * (n + 1))).F.σ.f (teich (tw hp (3 * (n + 1))).K (VV hp n j 0) i)
    = pw (tw hp (3 * (n + 1))).K (teich (tw hp (3 * (n + 1))).K (VV hp n j 0) i) (k + 2)
  | 0 => sig_vr hp _ _
  | _ + 1 => by
    show (tw hp (3 * (n + 1))).F.σ.f (tw hp (3 * (n + 1))).K.zero = _
    rw [(tw hp (3 * (n + 1))).F.σ.zero]; exact (zero_pw _ (k + 1)).symm

/-- **[a]·[b] = [a b] over every commutative ring.** -/
theorem teich_mul_any (a b : S) (n : Nat) : wmul hp L (teich L a) (teich L b) n = teich L (L.mul a b) n := by
  let B := tw hp (3 * (n + 1))
  let Y : V3 → Nat → S := pr (teich L a) (teich L b)
  let φ := evT hp L (asg Y) (3 * (n + 1))
  let X : V3 → Nat → B.T := fun j => teich B.K (VV hp n j 0)
  have hX : ∀ j i, B.F.σ.f (X j i) = pw B.K (X j i) (k + 2) := fun j i => sig_teich hp n j i
  have hA : Adm B.F (Ph B.K k (.mul (.v .x) (.v .y)) X) := adm_ph B.F X hX _
  have hy0 : ∀ j, φ.f (VV hp n j 0) = Y j 0 := fun j => ev_vv hp L Y n j 0 (Nat.zero_lt_succ n)
  have hxy : ∀ j i, i < n + 1 → φ.f (X j i) = Y j i := fun j i _ => by
    show φ.f (teich B.K (VV hp n j 0) i) = Y j i
    rw [hm_teich φ, hy0 j]
    cases j with
    | x => cases i with
      | zero => rfl
      | succ _ => rfl
    | y => cases i with
      | zero => rfl
      | succ _ => rfl
    | z => cases i with
      | zero => rfl
      | succ _ => rfl
  have hcoord : wc B.F (Ph B.K k (.mul (.v .x) (.v .y)) X) n = teich B.K (B.K.mul (VV hp n .x 0) (VV hp n .y 0)) n :=
    LibWittOps.teich_mul_w B.K k (fr_nzd B.F) n _ _ _
      (fun m _ => (wc_ghost B.F hp _ hA m).trans rfl) n (Nat.lt_succ_self n)
  have e1 : φ.f (wc B.F (Ph B.K k (.mul (.v .x) (.v .y)) X) n) = wmul hp L (teich L a) (teich L b) n := by
    rw [op_nat hp L B.F φ _ X hA n]
    exact op_ext hp L _ _ _ n hxy
  rw [← e1, hcoord, hm_teich φ, φ.mul, hy0 .x, hy0 .y]
  rfl

theorem teich_zero (i : Nat) : teich L L.zero i = wzero L i := by
  cases i with
  | zero => rfl
  | succ _ => rfl

theorem teich_one (i : Nat) : teich L L.one i = wone L i := rfl

/-! ## Verschiebung -/

/-- **V(x + y) = V x + V y over every commutative ring.** -/
theorem vsh_add_any (x y : Nat → S) (n : Nat) : vsh L (wadd hp L x y) n = wadd hp L (vsh L x) (vsh L y) n := by
  let B := tw hp (3 * (n + 1))
  let Y : V3 → Nat → S := pr x y
  let φ := evT hp L (asg Y) (3 * (n + 1))
  let VS : V3 → Nat → B.T := fun j => vsh B.K (VV hp n j)
  have hV : ∀ j i, B.F.σ.f (VS j i) = pw B.K (VS j i) (k + 2) := fun j i => by
    cases i with
    | zero => show B.F.σ.f B.K.zero = _; rw [B.F.σ.zero]; exact (zero_pw _ (k + 1)).symm
    | succ i => exact sig_vr hp _ _
  have hA : Adm B.F (Ph B.K k (.add (.v .x) (.v .y)) (VV hp n)) := adm_ph B.F _ (fun _ _ => sig_vr hp _ _) _
  have hB : Adm B.F (Ph B.K k (.add (.v .x) (.v .y)) VS) := adm_ph B.F VS hV _
  let A := wc B.F (Ph B.K k (.add (.v .x) (.v .y)) (VV hp n))
  let C := wc B.F (Ph B.K k (.add (.v .x) (.v .y)) VS)
  have key : ∀ m, m < n + 1 → vsh B.K A m = C m := fun m hm =>
    LibWittOps.vsh_add_w B.K k (fr_nzd B.F) n (VV hp n .x) (VV hp n .y) A C
      (fun m' _ => (wc_ghost B.F hp _ hA m').trans rfl) (fun m' _ => (wc_ghost B.F hp _ hB m').trans rfl) m (Nat.lt_succ_of_lt hm)
  have hvv : ∀ j i, i < n + 1 → φ.f (VV hp n j i) = Y j i := fun j i hi => ev_vv hp L Y n j i hi
  have hAe : ∀ i, i < n + 1 → φ.f (A i) = wadd hp L x y i := fun i hi => by
    rw [op_nat hp L B.F φ _ (VV hp n) hA i]
    exact op_ext hp L _ _ _ i (fun j i' h' => hvv j i' (Nat.lt_of_lt_of_le h' hi))
  have hCe : φ.f (C n) = wadd hp L (vsh L x) (vsh L y) n := by
    rw [op_nat hp L B.F φ _ VS hB n]
    refine op_ext hp L _ _ _ n (fun j i hi => ?_)
    show φ.f (vsh B.K (VV hp n j) i) = _
    rw [hm_vsh φ]
    cases i with
    | zero => cases j with
      | x => rfl
      | y => rfl
      | z => rfl
    | succ i =>
      show φ.f (VV hp n j i) = _
      rw [hvv j i (Nat.lt_of_succ_lt hi)]
      cases j with
      | x => rfl
      | y => rfl
      | z => rfl
  rw [← hCe, ← key n (Nat.lt_succ_self n), hm_vsh φ]
  cases n with
  | zero => rfl
  | succ n' => exact (hAe n' (Nat.lt_succ_of_lt (Nat.lt_succ_self n'))).symm

end LibWittTeich

#print axioms LibWittTeich.hm_teich
#print axioms LibWittTeich.hm_vsh
#print axioms LibWittTeich.sig_teich
#print axioms LibWittTeich.teich_mul_any
#print axioms LibWittTeich.teich_zero
#print axioms LibWittTeich.teich_one
#print axioms LibWittTeich.vsh_add_any
