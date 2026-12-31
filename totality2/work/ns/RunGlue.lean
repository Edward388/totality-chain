/-
  ns/RunGlue.lean — T37 goal G795cnR3-S3b (gluing a run past a finite horizon): an approximate Crank–Nicolson
  sequence that starts at the truncated datum, takes eps-steps for t < M and has good states for t <= M extends to
  a good approximate run (stmt/NSCNR2.CNRunG, all t) equal to it on [0, M]: after M continue with the run of
  ns/CNRun from the good state a M. This is what the existence cell MidRunR3T.MidRunExistsT needs after T N.
    dM          t minus M by recursion on M (no core subtraction lemmas)
    dm_add      dM (s + M) M = s
    run_glue    the glued run
  Lean 4 core plus ns/CNRunG, hodge/NegKernel. Proofs by hand.
-/
import ns.CNRunG
import hodge.NegKernel

namespace RunGlue
open LibRat LibRing GalerkinQ GalerkinCN FlatV CNZero Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul

/-- t minus M. -/
def dM : Nat → Nat → Nat
  | t, 0 => t
  | t, m + 1 => dM (Nat.pred t) m

/-- dM (s + M) M = s. -/
theorem dm_add : ∀ (m s : Nat), dM (s + m) m = s
  | 0, _ => rfl
  | m + 1, s => dm_add m s

/-- **Gluing**: a sequence that is a good approximate run up to step M extends to a good approximate run. -/
theorem run_glue (L : List (K3 × V)) (ν : Q) (hν : ratPos.nn ν) (R Nn : Nat) (hN : 0 < Nn) (Mt : Nat)
    (a : Nat → K3 → V) (h0 : a 0 = trunc R (fieldOf L))
    (hs : ∀ t, t < Mt → CNStepE R ν (invQ (qI (Int.ofNat Nn))) (pow4 (invQ (qI (Int.ofNat Nn)))) (a t) (a (t + 1)))
    (hg : ∀ t, t ≤ Mt → GoodState R (a t)) :
    ∃ b : Nat → K3 → V, CNRunG R Nn ν L b ∧ ∀ t, t ≤ Mt → b t = a t := by
  cases Nn with
  | zero => exact absurd hN (Nat.lt_irrefl 0)
  | succ m =>
    have eq : qI (Int.ofNat (m + 1)) = castN ratR (m + 1) := (RatArch.cast_q (m + 1)).symm
    have hτ : ratPos.nn (invQ (qI (Int.ofNat (m + 1)))) := by
      rw [eq]
      exact CNParam.iv_nn m
    have hτ0 : invQ (qI (Int.ofNat (m + 1))) ≠ zeroQ := by
      rw [eq]
      intro h0'
      have t := CNParam.inv_one m
      rw [h0'] at t
      have z0 : M (castN ratR (m + 1)) ratR.zero = ratR.zero := by lib_ring
      exact LibRat.one_ne_zero (t.symm.trans z0)
    have hε : ratPos.nn (pow4 (invQ (qI (Int.ofNat (m + 1))))) := ratPos.nn_mul _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
    have hsq : ∀ x : Q, x ≠ zeroQ → M x x ≠ zeroQ := fun x hx h0' =>
      match rat_noZD x x h0' with
      | Or.inl e => hx e
      | Or.inr e => hx e
    have hε0 : pow4 (invQ (qI (Int.ofNat (m + 1)))) ≠ zeroQ := hsq _ (hsq _ hτ0)
    let g0 : {c : K3 → V // CNRun.Good R c} := ⟨a Mt, hg Mt (Nat.le_refl Mt)⟩
    let rr := CNRun.run CNRunE.decCfg R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1))))) hε hε0 hν hτ g0
    let b : Nat → K3 → V := fun t => if t ≤ Mt then a t else (rr (dM t Mt)).1
    have lo : ∀ t, t ≤ Mt → b t = a t := fun t ht => ite_eq_left ht
    have hi : ∀ s, b (Mt + s) = (rr s).1 := by
      intro s
      cases s with
      | zero => exact ite_eq_left (Nat.le_refl Mt)
      | succ s =>
        have nle : ¬ (Mt + (s + 1) ≤ Mt) := fun h =>
          Nat.lt_irrefl Mt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right Mt s) (Nat.lt_succ_self (Mt + s))) h)
        have e1 : b (Mt + (s + 1)) = (rr (dM (Mt + (s + 1)) Mt)).1 := ite_eq_right nle
        rw [e1, Nat.add_comm Mt (s + 1), dm_add Mt (s + 1)]
    refine ⟨b, ⟨⟨?_, ?_⟩, ?_⟩, lo⟩
    · rw [lo 0 (Nat.zero_le Mt)]
      exact h0
    · intro t
      cases Nat.lt_or_ge t Mt with
      | inl h =>
        rw [lo t (Nat.le_of_lt h), lo (t + 1) h]
        exact hs t h
      | inr h =>
        obtain ⟨s, es⟩ := NegKernel.le_ex h
        subst es
        rw [hi s]
        show CNStepE R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1))))) (rr s).1 (b (Mt + (s + 1)))
        rw [hi (s + 1)]
        exact CNRun.run_ok CNRunE.decCfg R ν (invQ (qI (Int.ofNat (m + 1)))) (pow4 (invQ (qI (Int.ofNat (m + 1))))) hε hε0 hν hτ g0 s
    · intro t
      cases Nat.lt_or_ge t Mt with
      | inl h =>
        rw [lo t (Nat.le_of_lt h)]
        exact hg t (Nat.le_of_lt h)
      | inr h =>
        obtain ⟨s, es⟩ := NegKernel.le_ex h
        subst es
        rw [hi s]
        exact (rr s).2

end RunGlue

#print axioms RunGlue.dM
#print axioms RunGlue.dm_add
#print axioms RunGlue.run_glue
