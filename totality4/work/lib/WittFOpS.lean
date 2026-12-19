/-
  lib/WittFOpS.lean — T46 shared library: the Witt Frobenius up to equivalence commutes with every Witt operation, so it
  is a ring map of W(S) (lib/WittFS).
    fw_op_s           F(E at X) ≈ E at F X
    fw_add_s, fw_mul_s, fw_neg_s
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittFS

namespace LibWittFOpS
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibWittExist
  LibCReal LibSRingEv LibWittSR LibWittGhostS LibWittF LibWittFS

variable {T : Type} (S : SRing T) {k : Nat} (hp : Prime1 (k + 1))

/-- **F commutes with every Witt operation up to equivalence.** -/
theorem fw_op_s (E : Ex) (X : V3 → Nat → T) (n : Nat) :
    S.eqv (Fw_s S hp (opS hp S E X) n) (opS hp S E (fun j => Fw_s S hp (X j)) n) := by
  let B := tw hp (3 * (n + 1 + 1))
  let V := VV hp (n + 1)
  let φ := evTS S hp (asg X) (3 * (n + 1 + 1))
  let A := wc B.F (Ph B.K k E V)
  let Fx : V3 → Nat → B.T := fun j => wc B.F (fun m => ghost B.K k (V j) (m + 1))
  have hA : Adm B.F (Ph B.K k E V) := adm_vv hp (n + 1) E
  have gA : ∀ m, ghost B.K k A m = Ph B.K k E V m := wc_ghost B.F hp _ hA
  have hA1 : Adm B.F (fun m => ghost B.K k A (m + 1)) :=
    adm_congr B.F _ _ (fun m => (gA (m + 1)).symm) (adm_succ B.F _ hA)
  have gF : ∀ m, Ph B.K k E Fx m = Ph B.K k E V (m + 1) := fun m =>
    evE_ext B.K _ _ (fun j => wc_ghost B.F hp _ (adm_B hp n j) m) E
  have hF : Adm B.F (Ph B.K k E Fx) := adm_congr B.F _ _ (fun m => (gF m).symm) (adm_succ B.F _ hA)
  have eA : ∀ i, i < n + 1 + 1 → S.eqv (opS hp S E X i) (φ.f (A i)) := fun i hi =>
    S.symm (S.trans (op_nat_s hp S B.F φ E V hA i)
      (op_ext_s hp S E _ _ i (fun j' i' h' => ev_vv_s hp S X (n + 1) j' i' (Nat.lt_of_lt_of_le h' hi))))
  have eF : ∀ j i, i < n + 1 → S.eqv (Fw_s S hp (X j) i) (φ.f (Fx j i)) := fun j i hi =>
    S.symm (S.trans (frob_nat_s S hp B.F φ _ (adm_B hp n j) i)
      (fw_ext_s S hp _ _ i (fun i' h' => ev_vv_s hp S X (n + 1) j i' (Nat.lt_of_lt_of_le h' (Nat.succ_le_succ hi)))))
  have core : wc B.F (fun m => ghost B.K k A (m + 1)) n = wc B.F (Ph B.K k E Fx) n :=
    wc_uniq B.F hp _ hF _ n (fun m _ => (wc_ghost B.F hp _ hA1 m).trans ((gA (m + 1)).trans (gF m).symm)) n (Nat.lt_succ_self n)
  refine S.trans (fw_ext_s S hp _ (fun i => φ.f (A i)) n eA) (S.trans (S.symm (frob_nat_s S hp B.F φ A hA1 n)) ?_)
  rw [core]
  exact S.trans (op_nat_s hp S B.F φ E Fx hF n) (op_ext_s hp S E _ _ n (fun j i hi => S.symm (eF j i hi)))

theorem fw_add_s (a b : Nat → T) (n : Nat) :
    S.eqv (Fw_s S hp (wadd_s hp S a b) n) (wadd_s hp S (Fw_s S hp a) (Fw_s S hp b) n) :=
  S.trans (fw_op_s S hp _ _ n) (op_ext_s hp S _ _ _ n (fun j _ _ => by
    cases j with
    | x => exact S.refl _
    | y => exact S.refl _
    | z => exact S.refl _))

theorem fw_mul_s (a b : Nat → T) (n : Nat) :
    S.eqv (Fw_s S hp (wmul_s hp S a b) n) (wmul_s hp S (Fw_s S hp a) (Fw_s S hp b) n) :=
  S.trans (fw_op_s S hp _ _ n) (op_ext_s hp S _ _ _ n (fun j _ _ => by
    cases j with
    | x => exact S.refl _
    | y => exact S.refl _
    | z => exact S.refl _))

theorem fw_neg_s (a : Nat → T) (n : Nat) :
    S.eqv (Fw_s S hp (wneg_s hp S a) n) (wneg_s hp S (Fw_s S hp a) n) :=
  S.trans (fw_op_s S hp _ _ n) (op_ext_s hp S _ _ _ n (fun j _ _ => by
    cases j with
    | x => exact S.refl _
    | y => exact S.refl _
    | z => exact S.refl _))

end LibWittFOpS

#print axioms LibWittFOpS.fw_op_s
#print axioms LibWittFOpS.fw_add_s
#print axioms LibWittFOpS.fw_mul_s
#print axioms LibWittFOpS.fw_neg_s
