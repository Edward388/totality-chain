/-
  lib/WittF.lean — T46 shared library: the Witt Frobenius F over an arbitrary commutative ring, defined by
  w_n(F x) = w_(n+1)(x) in the universal ring Z[X_i, Y_i, Z_i] and carried over by evaluation (lib/WittAny).
    Fw L x            the Frobenius of the Witt vector x
    adm_shift         the shifted ghost components of a vector with σ(x_i) = x_i^p are admissible
    frob_nat          naturality: φ(F x) = F(φ x) for homomorphisms from rings with a Frobenius lift
    fw_ext            (F x)_n depends only on x_0, …, x_(n+1)
    fw_ghost          w_n(F x) = w_(n+1)(x)
    fw_op             F commutes with every Witt operation: F(E at X) = E at F X
    fw_add, fw_mul, fw_neg      F is a ring endomorphism of W(R)
    fw_teich          F[a] = [a^p]
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittTeich

namespace LibWittF
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibWittExist
  LibFrobLift LibWittTeich

variable {k : Nat} (hp : Prime1 (k + 1))

/-! ## Admissibility of shifted ghost components -/

theorem div_down {R : Type} (K : CRing R) (q : R) (m : Nat) (x : R) (h : Div K q (m + 1) x) : Div K q m x := by
  obtain ⟨t, ht⟩ := h
  exact ⟨K.mul q t, by rw [ht]; show K.mul (K.mul (pw K q m) q) t = _; generalize pw K q m = u; lib_ring⟩

theorem adm_succ {R : Type} {K : CRing R} (F : FR k K) (Φ : Nat → R) (h : Adm F Φ) : Adm F (fun m => Φ (m + 1)) :=
  fun n => div_down K _ _ _ (h (n + 1))

theorem adm_shift {R : Type} {K : CRing R} (F : FR k K) (Y : Nat → R) (hY : ∀ i, F.σ.f (Y i) = pw K (Y i) (k + 2)) :
    Adm F (fun m => ghost K k Y (m + 1)) :=
  fun n => LibWittFV.phi_frob K (toEndo F) k Y hY n

theorem adm_congr {R : Type} {K : CRing R} (F : FR k K) (Φ Ψ : Nat → R) (e : ∀ m, Φ m = Ψ m) (h : Adm F Φ) : Adm F Ψ :=
  fun n => by rw [← e n, ← e (n + 1)]; exact h n

/-! ## The Frobenius -/

section Op
variable {S : Type} (L : CRing S)

/-- **The Witt Frobenius.** -/
def Fw (x : Nat → S) (n : Nat) : S :=
  (evT hp L (asg (pr x x)) (3 * (n + 1 + 1))).f
    (wc (tw hp (3 * (n + 1 + 1))).F (fun m => ghost (tw hp (3 * (n + 1 + 1))).K k (VV hp (n + 1) .x) (m + 1)) n)

theorem adm_B (n : Nat) (j : V3) :
    Adm (tw hp (3 * (n + 1 + 1))).F (fun m => ghost (tw hp (3 * (n + 1 + 1))).K k (VV hp (n + 1) j) (m + 1)) :=
  adm_shift (tw hp (3 * (n + 1 + 1))).F _ (fun _ => sig_vr hp _ _)

theorem fw_ext (x y : Nat → S) (n : Nat) (h : ∀ i, i < n + 1 + 1 → x i = y i) : Fw hp L x n = Fw hp L y n :=
  ev_eq hp L (pr y y) (n + 1) (evT hp L (asg (pr x x)) (3 * (n + 1 + 1)))
    (fun j i hi => (ev_vv hp L (pr x x) (n + 1) j i hi).trans (match j with
      | .x => h i hi
      | .y => h i hi
      | .z => h i hi)) _

/-- **Naturality of F.** -/
theorem frob_nat {R : Type} {K : CRing R} (F : FR k K) (φ : Hm K L) (Y : Nat → R) (hA : Adm F (fun m => ghost K k Y (m + 1)))
    (n : Nat) : φ.f (wc F (fun m => ghost K k Y (m + 1)) n) = Fw hp L (fun i => φ.f (Y i)) n := by
  let B := tw hp (3 * (n + 1 + 1))
  let ψ := evT hp K (asg (pr Y Y)) (3 * (n + 1 + 1))
  have h1 : ψ.f (wc B.F (fun m => ghost B.K k (VV hp (n + 1) .x) (m + 1)) n) = wc F (fun m => ghost K k Y (m + 1)) n := by
    refine wc_uniq F hp _ hA (fun i => ψ.f (wc B.F (fun m => ghost B.K k (VV hp (n + 1) .x) (m + 1)) i)) n (fun m hm => ?_) n
      (Nat.lt_succ_self n)
    rw [← hm_ghost ψ, wc_ghost B.F hp _ (adm_B hp n .x) m, hm_ghost]
    exact ghost_ext K k _ _ (m + 1) (fun i hi => ev_vv hp K (pr Y Y) (n + 1) .x i
      (Nat.lt_of_lt_of_le hi (Nat.succ_le_succ hm)))
  rw [← h1]
  exact ev_eq hp L (pr (fun i => φ.f (Y i)) (fun i => φ.f (Y i))) (n + 1) (hcomp φ ψ) (fun j i hi => by
    show φ.f (ψ.f (VV hp (n + 1) j i)) = _
    rw [ev_vv hp K (pr Y Y) (n + 1) j i hi]
    cases j with
    | x => rfl
    | y => rfl
    | z => rfl) _

/-- **w_n(F x) = w_(n+1)(x).** -/
theorem fw_ghost (x : Nat → S) (n : Nat) : ghost L k (Fw hp L x) n = ghost L k x (n + 1) := by
  let B := tw hp (3 * (n + 1 + 1))
  let φ := evT hp L (asg (pr x x)) (3 * (n + 1 + 1))
  let C := wc B.F (fun m => ghost B.K k (VV hp (n + 1) .x) (m + 1))
  have e : ∀ i, i < n + 1 → Fw hp L x i = φ.f (C i) := fun i hi => by
    rw [frob_nat hp L B.F φ _ (adm_B hp n .x) i]
    exact fw_ext hp L _ _ i (fun i' h' => (ev_vv hp L (pr x x) (n + 1) .x i' (Nat.lt_of_lt_of_le h' (Nat.succ_le_succ hi))).symm)
  rw [ghost_ext L k _ _ n e, ← hm_ghost φ, wc_ghost B.F hp _ (adm_B hp n .x) n, hm_ghost]
  exact ghost_ext L k _ _ (n + 1) (fun i hi => ev_vv hp L (pr x x) (n + 1) .x i hi)

/-- **F commutes with every Witt operation.** -/
theorem fw_op (E : Ex) (X : V3 → Nat → S) (n : Nat) : Fw hp L (opW hp L E X) n = opW hp L E (fun j => Fw hp L (X j)) n := by
  let B := tw hp (3 * (n + 1 + 1))
  let V := VV hp (n + 1)
  let φ := evT hp L (asg X) (3 * (n + 1 + 1))
  let A := wc B.F (Ph B.K k E V)
  let Fx : V3 → Nat → B.T := fun j => wc B.F (fun m => ghost B.K k (V j) (m + 1))
  have hA : Adm B.F (Ph B.K k E V) := adm_vv hp (n + 1) E
  have gA : ∀ m, ghost B.K k A m = Ph B.K k E V m := wc_ghost B.F hp _ hA
  have hA1 : Adm B.F (fun m => ghost B.K k A (m + 1)) :=
    adm_congr B.F _ _ (fun m => (gA (m + 1)).symm) (adm_succ B.F _ hA)
  have gF : ∀ m, Ph B.K k E Fx m = Ph B.K k E V (m + 1) := fun m =>
    evE_ext B.K _ _ (fun j => wc_ghost B.F hp _ (adm_B hp n j) m) E
  have hF : Adm B.F (Ph B.K k E Fx) := adm_congr B.F _ _ (fun m => (gF m).symm) (adm_succ B.F _ hA)
  have eA : ∀ i, i < n + 1 + 1 → opW hp L E X i = φ.f (A i) := fun i hi => by
    rw [op_nat hp L B.F φ E V hA i]
    exact op_ext hp L E _ _ i (fun j' i' h' => (ev_vv hp L X (n + 1) j' i' (Nat.lt_of_lt_of_le h' hi)).symm)
  have eF : ∀ j i, i < n + 1 → Fw hp L (X j) i = φ.f (Fx j i) := fun j i hi => by
    rw [frob_nat hp L B.F φ _ (adm_B hp n j) i]
    exact fw_ext hp L _ _ i (fun i' h' => (ev_vv hp L X (n + 1) j i' (Nat.lt_of_lt_of_le h' (Nat.succ_le_succ hi))).symm)
  have core : wc B.F (fun m => ghost B.K k A (m + 1)) n = wc B.F (Ph B.K k E Fx) n :=
    wc_uniq B.F hp _ hF _ n (fun m _ => (wc_ghost B.F hp _ hA1 m).trans ((gA (m + 1)).trans (gF m).symm)) n (Nat.lt_succ_self n)
  rw [fw_ext hp L _ (fun i => φ.f (A i)) n eA, ← frob_nat hp L B.F φ A hA1 n, core, op_nat hp L B.F φ E Fx hF n]
  exact op_ext hp L E _ _ n (fun j i hi => (eF j i hi).symm)

theorem fw_add (a b : Nat → S) (n : Nat) : Fw hp L (wadd hp L a b) n = wadd hp L (Fw hp L a) (Fw hp L b) n := by
  refine (fw_op hp L _ _ n).trans (op_ext hp L _ _ _ n (fun j i _ => ?_))
  cases j with
  | x => rfl
  | y => rfl
  | z => rfl

theorem fw_mul (a b : Nat → S) (n : Nat) : Fw hp L (wmul hp L a b) n = wmul hp L (Fw hp L a) (Fw hp L b) n := by
  refine (fw_op hp L _ _ n).trans (op_ext hp L _ _ _ n (fun j i _ => ?_))
  cases j with
  | x => rfl
  | y => rfl
  | z => rfl

theorem fw_neg (a : Nat → S) (n : Nat) : Fw hp L (wneg hp L a) n = wneg hp L (Fw hp L a) n := by
  refine (fw_op hp L _ _ n).trans (op_ext hp L _ _ _ n (fun j i _ => ?_))
  cases j with
  | x => rfl
  | y => rfl
  | z => rfl

/-- **F[a] = [a^p].** -/
theorem fw_teich (a : S) (n : Nat) : Fw hp L (teich L a) n = teich L (pw L a (k + 2)) n := by
  let B := tw hp (3 * (n + 1 + 1))
  let a' := VV hp (n + 1) .x 0
  let φ := evT hp L (asg (pr (teich L a) (teich L a))) (3 * (n + 1 + 1))
  have hT : Adm B.F (fun m => ghost B.K k (teich B.K a') (m + 1)) := adm_shift B.F _ (fun i => sig_teich hp (n + 1) .x i)
  have ha : φ.f a' = a := ev_vv hp L _ (n + 1) .x 0 (Nat.zero_lt_succ _)
  have core : wc B.F (fun m => ghost B.K k (teich B.K a') (m + 1)) n = teich B.K (pw B.K a' (k + 2)) n := by
    refine (wc_uniq B.F hp _ hT (teich B.K (pw B.K a' (k + 2))) n (fun m _ => ?_) n (Nat.lt_succ_self n)).symm
    rw [ghost_teich, ghost_teich, ← LibEuler.pw_mul_r]
    exact congrArg (pw B.K a') (show (k + 2) * Nat.pow (k + 2) m = Nat.pow (k + 2) (m + 1) by
      show (k + 2) * Nat.pow (k + 2) m = Nat.pow (k + 2) m * (k + 2); lib_nat)
  have e1 : Fw hp L (teich L a) n = φ.f (wc B.F (fun m => ghost B.K k (teich B.K a') (m + 1)) n) := by
    rw [frob_nat hp L B.F φ _ hT n]
    exact fw_ext hp L _ _ n (fun i _ => by rw [hm_teich φ, ha])
  rw [e1, core, hm_teich φ, hm_pw, ha]

end Op
end LibWittF

#print axioms LibWittF.div_down
#print axioms LibWittF.adm_succ
#print axioms LibWittF.adm_shift
#print axioms LibWittF.adm_congr
#print axioms LibWittF.Fw
#print axioms LibWittF.adm_B
#print axioms LibWittF.fw_ext
#print axioms LibWittF.frob_nat
#print axioms LibWittF.fw_ghost
#print axioms LibWittF.fw_op
#print axioms LibWittF.fw_add
#print axioms LibWittF.fw_mul
#print axioms LibWittF.fw_neg
#print axioms LibWittF.fw_teich
