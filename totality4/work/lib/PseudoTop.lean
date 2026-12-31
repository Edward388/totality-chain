/-
  lib/PseudoTop.lean — T46 shared library: top cohomology of a connected oriented pseudomanifold (agent1 SC S4c).
  A list of steps s = (σ, F, i) is applied in order (lib/TransferStep.stepC: kill the value at σ through the face F,
  its i-th face). Good L: each σ has F only as its i-th face, and no later step uses a face of σ (a spanning tree of
  the dual graph, leaves first). For a cycle γ = (r, ε) :: γ' (ε² = 1) whose other simplices are all killed:
    cob_add, steps_cobd   φ = (steps applied to φ) + δχ for an explicit χ
    apply_other           a simplex with none of the later faces is not changed
    killed                Good L ⇒ every σ of a step has value 0 after the steps
    top_cobd              ⟨φ, γ⟩ = 0 ⇒ φ = δχ on every simplex of γ   (H^d = R through ⟨·, γ⟩)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TransferStep

namespace LibPseudoTop
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibSphereFund LibSumOne LibTransferStep

variable {R : Type} (K : CRing R) (d : Nat)

/-- A step: (σ, F, i). -/
abbrev St := List Nat × List Nat × Nat

def apply : List St → (List Nat → R) → List Nat → R
  | [], φ => φ
  | s :: L, φ => apply L (stepC K d s.2.2 s.2.1 s.1 φ)

/-- The total primitive. -/
def chi : List St → (List Nat → R) → List Nat → R
  | [], _ => fun _ => K.zero
  | s :: L, φ => fun τ => K.add (K.mul (K.mul (φ s.1) (sg K s.2.2)) (ind K s.2.1 τ)) (chi L (stepC K d s.2.2 s.2.1 s.1 φ) τ)

theorem cob_add (a b : List Nat → R) (ρ : List Nat) :
    cob K d (fun τ => K.add (a τ) (b τ)) ρ = K.add (cob K d a ρ) (cob K d b ρ) :=
  (sum_ext (toSemi K) _ _ (fun k => by
    show K.mul (sg K k) (K.add (a (del ρ k)) (b (del ρ k))) = K.add (K.mul (sg K k) (a (del ρ k))) (K.mul (sg K k) (b (del ρ k)))
    lib_ring) _).trans (sum_add (toSemi K) _ _ _)

theorem cob_zero (ρ : List Nat) : cob K d (fun _ => K.zero) ρ = K.zero :=
  (sum_ext (toSemi K) _ _ (fun k => by show K.mul (sg K k) K.zero = K.zero; lib_ring) _).trans
    (sum_zero (toSemi K) _)

theorem steps_cobd : ∀ (L : List St) (φ : List Nat → R) (ρ : List Nat),
    φ ρ = K.add (apply K d L φ ρ) (cob K d (chi K d L φ) ρ)
  | [], φ, ρ => by
    show φ ρ = K.add (φ ρ) (cob K d (fun _ => K.zero) ρ)
    rw [cob_zero]; lib_ring
  | s :: L, φ, ρ => by
    have h1 := step_cobd K d s.2.2 s.2.1 s.1 φ ρ
    have h2 := steps_cobd L (stepC K d s.2.2 s.2.1 s.1 φ) ρ
    show φ ρ = K.add (apply K d L (stepC K d s.2.2 s.2.1 s.1 φ) ρ)
      (cob K d (fun τ => K.add (K.mul (K.mul (φ s.1) (sg K s.2.2)) (ind K s.2.1 τ))
        (chi K d L (stepC K d s.2.2 s.2.1 s.1 φ) τ)) ρ)
    rw [cob_add, h1, h2]; lib_ring

/-- No face of ρ is F. -/
def NoF (ρ F : List Nat) : Prop := ∀ k, k < d + 1 → lbeq (del ρ k) F = false

def AllSt (P : St → Prop) : List St → Prop
  | [] => True
  | s :: L => P s ∧ AllSt P L

def Good : List St → Prop
  | [] => True
  | s :: L => (s.2.2 < d + 1 ∧ lbeq (del s.1 s.2.2) s.2.1 = true ∧
      ∀ k, k < d + 1 → Nat.beq k s.2.2 = false → lbeq (del s.1 k) s.2.1 = false) ∧
    AllSt (fun s' => NoF d s.1 s'.2.1) L ∧ Good L

theorem apply_other (ρ : List Nat) : ∀ (L : List St) (φ : List Nat → R), AllSt (fun s' => NoF d ρ s'.2.1) L →
    apply K d L φ ρ = φ ρ
  | [], _, _ => rfl
  | s :: L, φ, h => by
    show apply K d L (stepC K d s.2.2 s.2.1 s.1 φ) ρ = φ ρ
    rw [apply_other ρ L _ h.2]; exact step_other K d s.2.2 s.2.1 s.1 ρ φ h.1

theorem killed : ∀ (L : List St) (φ : List Nat → R), Good d L → AllSt (fun s => apply K d L φ s.1 = K.zero) L
  | [], _, _ => trivial
  | s :: L, φ, h => by
    refine ⟨?_, killed L (stepC K d s.2.2 s.2.1 s.1 φ) h.2.2⟩
    show apply K d L (stepC K d s.2.2 s.2.1 s.1 φ) s.1 = K.zero
    rw [apply_other K d s.1 L _ h.2.1]
    exact step_sigma K d s.2.2 s.2.1 s.1 φ h.1.1 h.1.2.1 h.1.2.2

/-- σ is the simplex of some step of L. -/
def InSt (σ : List Nat) : List St → Prop
  | [] => False
  | s :: L => s.1 = σ ∨ InSt σ L

theorem zero_of_in {P : List Nat → Prop} : ∀ (L : List St), AllSt (fun s => P s.1) L → ∀ σ, InSt σ L → P σ
  | [], _, _, h => nomatch h
  | s :: L, hA, σ, h => by
    cases h with
    | inl e => exact e ▸ hA.1
    | inr h => exact zero_of_in L hA.2 σ h

/-- Every simplex of the chain satisfies P. -/
def AllE (P : List Nat → Prop) : Chn R → Prop
  | [] => True
  | e :: γ => P e.1 ∧ AllE P γ

theorem ev_zero_on (φ : List Nat → R) : ∀ γ : Chn R, AllE (fun σ => φ σ = K.zero) γ → ev K φ γ = K.zero
  | [], _ => rfl
  | e :: γ, h => by
    rw [ev_cons, h.1, ev_zero_on φ γ h.2]; lib_ring

theorem alle_imp {P Q : List Nat → Prop} (hPQ : ∀ σ, P σ → Q σ) : ∀ γ : Chn R, AllE P γ → AllE Q γ
  | [], _ => trivial
  | _ :: γ, h => ⟨hPQ _ h.1, alle_imp hPQ γ h.2⟩

/-- **Top cohomology of a connected oriented pseudomanifold.** -/
theorem top_cobd (L : List St) (hL : Good d L) (r : List Nat) (ε : R) (hε : K.mul ε ε = K.one) (γ' : Chn R)
    (hcyc : ∀ χ : List Nat → R, ev K χ (bdc K d ((r, ε) :: γ')) = K.zero)
    (hcov : AllE (fun σ => InSt σ L) γ') (φ : List Nat → R) (hφ : ev K φ ((r, ε) :: γ') = K.zero) :
    ∃ χ : List Nat → R, φ r = cob K d χ r ∧ AllE (fun σ => φ σ = cob K d χ σ) γ' := by
  refine ⟨chi K d L φ, ?_, ?_⟩
  · have hk : ∀ σ, InSt σ L → apply K d L φ σ = K.zero :=
      zero_of_in (P := fun σ => apply K d L φ σ = K.zero) L (killed K d L φ hL)
    have e1 : ev K φ ((r, ε) :: γ')
        = K.add (ev K (apply K d L φ) ((r, ε) :: γ')) (ev K (cob K d (chi K d L φ)) ((r, ε) :: γ')) := by
      rw [← ev_add]; exact ev_ext K (fun ρ => steps_cobd K d L φ ρ) _
    rw [hφ, ← ev_bd, hcyc, ev_cons K (apply K d L φ) (r, ε) γ', ev_zero_on K _ γ' (alle_imp hk γ' hcov)] at e1
    have z : apply K d L φ r = K.zero := by
      have e2 : K.mul ε (apply K d L φ r) = K.zero := by
        show K.mul ε (apply K d L φ r) = K.zero
        rw [show K.mul ε (apply K d L φ r) = K.add (K.add (K.mul ε (apply K d L φ r)) K.zero) K.zero by lib_ring]
        exact e1.symm
      rw [show apply K d L φ r = K.mul (K.mul ε ε) (apply K d L φ r) by rw [hε]; lib_ring,
        show K.mul (K.mul ε ε) (apply K d L φ r) = K.mul ε (K.mul ε (apply K d L φ r)) by lib_ring, e2]; lib_ring
    rw [steps_cobd K d L φ r, z]; lib_ring
  · exact alle_imp (fun σ hσ => by
      rw [steps_cobd K d L φ σ, zero_of_in (P := fun σ => apply K d L φ σ = K.zero) L (killed K d L φ hL) σ hσ]
      lib_ring) γ' hcov

end LibPseudoTop

#print axioms LibPseudoTop.cob_add
#print axioms LibPseudoTop.steps_cobd
#print axioms LibPseudoTop.apply_other
#print axioms LibPseudoTop.killed
#print axioms LibPseudoTop.top_cobd

#print axioms LibPseudoTop.cob_zero
#print axioms LibPseudoTop.zero_of_in
#print axioms LibPseudoTop.ev_zero_on
#print axioms LibPseudoTop.alle_imp
