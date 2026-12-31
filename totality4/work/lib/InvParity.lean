/-
  lib/InvParity.lean — T46 shared library, cycle 628 (G399, G400): parity of fixed points of involutions and e4 of 4×4.

  Any commutative ring, τ(τx) = x, sum invariant under τ, code injective, fx x = [τx = x]:
    inv_par     Σ_x (1 − [τx = x]) = S + S       (non-fixed points come in pairs)
    inv_par2    two involutions: Σ [τ₁x = x] − Σ [τ₂x = x] = 2·(…)        (numbers of fixed points have the same parity)
    e4_four     4×4: e4 = det                                      (E4Rec, CharPolyC.cn)
  (Zagier's proof of the two-squares theorem, Wilson-theorem-style pairing.)
  Lean 4 core only, no axioms.
-/
import lib.E4Rec

namespace LibInvParity
open DetChain LibRing LibSum LibSemi LibLegSum LibOrbitP LibOrbitGen

variable {R : Type} (K : CRing R) {A : Type} (dec : DecidableEq A)

def fx (τ : A → A) (x : A) : R := @indK R (toSemi K) (@decide (τ x = x) (dec (τ x) x))

theorem fx_tau (τ : A → A) (hτ : ∀ x, τ (τ x) = x) (x : A) : fx K dec τ (τ x) = fx K dec τ x := by
  unfold fx
  rw [@LibGS.decide_congr (τ (τ x) = τ x) (τ x = x) (dec _ _) (dec _ _)
    (fun h => by rw [hτ] at h; exact h.symm) (fun h => by rw [hτ]; exact h.symm)]

/-- **Σ (1 − [τx = x]) = S + S.** -/
theorem inv_par (τ : A → A) (code : A → Nat) (els : List A) (hinj : ∀ u v, code u = code v → u = v) (hτ : ∀ x, τ (τ x) = x)
    (hperm : ∀ f : A → R, sum (toSemi K) f els = sum (toSemi K) (fun x => f (τ x)) els) :
    ∃ S, sum (toSemi K) (fun x => K.add K.one (K.neg (fx K dec τ x))) els = K.add S S := by
  have h := orbit_gen K τ code 1 els hinj (fun x => hτ x) hperm (fun x => K.add K.one (K.neg (fx K dec τ x)))
    (fun x => by show K.add K.one (K.neg (fx K dec τ (τ x))) = _; rw [fx_tau K dec τ hτ x])
    (fun x d h0 hd e => by
      have d1 : d = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hd) h0
      rw [d1] at e
      have e' : τ x = x := e
      unfold fx; rw [@decide_eq_true _ (dec _ _) e']; show K.add K.one (K.neg K.one) = K.zero; lib_ring) dec
  refine ⟨sum (toSemi K) (fun x => K.mul (K.add K.one (K.neg (fx K dec τ x))) (Ls K τ code 1 x)) els, h.trans ?_⟩
  show K.add _ (K.add _ K.zero) = _
  generalize sum (toSemi K) (fun x => K.mul (K.add K.one (K.neg (fx K dec τ x))) (Ls K τ code 1 x)) els = S; show K.add S (K.add S K.zero) = _; lib_ring

/-- **The numbers of fixed points of two involutions have the same parity.** -/
theorem inv_par2 (τ σ : A → A) (code : A → Nat) (els : List A) (hinj : ∀ u v, code u = code v → u = v)
    (hτ : ∀ x, τ (τ x) = x) (hσ : ∀ x, σ (σ x) = x)
    (hpτ : ∀ f : A → R, sum (toSemi K) f els = sum (toSemi K) (fun x => f (τ x)) els)
    (hpσ : ∀ f : A → R, sum (toSemi K) f els = sum (toSemi K) (fun x => f (σ x)) els) :
    ∃ S, K.add (sum (toSemi K) (fx K dec τ) els) (K.neg (sum (toSemi K) (fx K dec σ) els)) = K.add S S := by
  obtain ⟨S1, h1⟩ := inv_par K dec τ code els hinj hτ hpτ
  obtain ⟨S2, h2⟩ := inv_par K dec σ code els hinj hσ hpσ
  have e1 : sum (toSemi K) (fun x => K.add K.one (K.neg (fx K dec τ x))) els
      = K.add (sum (toSemi K) (fun _ => K.one) els) (K.neg (sum (toSemi K) (fx K dec τ) els)) := by
    refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
    exact congr (congrArg K.add rfl) (LibSum.sum_neg K _ _)
  have e2 : sum (toSemi K) (fun x => K.add K.one (K.neg (fx K dec σ x))) els
      = K.add (sum (toSemi K) (fun _ => K.one) els) (K.neg (sum (toSemi K) (fx K dec σ) els)) := by
    refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
    exact congr (congrArg K.add rfl) (LibSum.sum_neg K _ _)
  rw [e1] at h1; rw [e2] at h2
  refine ⟨K.add S2 (K.neg S1), ?_⟩
  generalize sum (toSemi K) (fun _ => K.one) els = N at h1 h2
  generalize sum (toSemi K) (fx K dec τ) els = F1 at h1 ⊢
  generalize sum (toSemi K) (fx K dec σ) els = F2 at h2 ⊢
  have e : K.add F1 (K.neg F2) = K.add (K.add N (K.neg F2)) (K.neg (K.add N (K.neg F1))) := by lib_ring
  rw [e, h1, h2]; lib_ring

theorem e4_four (M : Nat → Nat → R) : LibE4Rec.e4 K 4 M = LibDet.det K 4 M :=
  (LibE4Rec.c4_e4 K 4 M).symm.trans (LibCharPolyC.cn K 4 M)

end LibInvParity

#print axioms LibInvParity.inv_par
#print axioms LibInvParity.inv_par2
#print axioms LibInvParity.e4_four

#print axioms LibInvParity.fx_tau
