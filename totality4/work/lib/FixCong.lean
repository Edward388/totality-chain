/-
  lib/FixCong.lean — T46 shared library, cycle 642 (G432, G433): counting congruences for group actions.

    grp_count_int   for a free action (no collision points), (q+1) ∣ Σ_x 1 in the integers
    fix_cong        τ^p = id, p prime: Σ_x (1 − [τx = x]) = Σ_{i<p} S  — i.e. |X| ≡ |Fix τ| (mod p)
    fix_cong_int    in the integers: ∃ c, |X| − |Fix τ| = p·c
  Lean 4 core only, no axioms.
-/
import lib.OrbitGrp

namespace LibFixCong
open DetChain LibRing LibSum LibSemi LibLegSum LibOrbitP LibOrbitGen LibInvParity

variable {R : Type} (K : CRing R) {A : Type}

theorem grp_count_int (g : Nat → A → A) (code : A → Nat) (q : Nat) (els : List A) (hinj : ∀ u v, code u = code v → u = v)
    (hsurj : ∀ j l, j < q + 1 → l < q + 1 → ∃ i, i < q + 1 ∧ ∀ x, g i (g j x) = g l x)
    (hclos : ∀ i j, i < q + 1 → j < q + 1 → ∃ l, l < q + 1 ∧ ∀ x, g i (g j x) = g l x)
    (hperm : ∀ i, i < q + 1 → ∀ f : A → Int, sum (toSemi LibInt.intR) f els = sum (toSemi LibInt.intR) (fun x => f (g i x)) els)
    (hfree : ∀ x i j, i < q + 1 → j < q + 1 → i ≠ j → g i x ≠ g j x) (dec : DecidableEq A) :
    ∃ c : Int, sum (toSemi LibInt.intR) (fun _ => (1 : Int)) els = Int.ofNat (q + 1) * c :=
  ⟨_, (LibOrbitGrp.grp_orbit LibInt.intR g code q els hinj hsurj hclos hperm (fun _ => (1 : Int)) (fun _ _ _ => rfl)
    (fun x i j hi hj hne e => absurd e (hfree x i j hi hj hne)) dec).trans (LibOrbitCount.sum_const_int (q + 1) _)⟩

/-- **τ^p = id, p prime ⇒ Σ (1 − [τx = x]) = Σ_{i<p} S.** -/
theorem fix_cong (dec : DecidableEq A) (τ : A → A) (code : A → Nat) (q : Nat) (els : List A)
    (hpr : ∀ d, d ∣ q + 1 → d = 1 ∨ d = q + 1)
    (hinj : ∀ u v, code u = code v → u = v) (hper : ∀ x, it τ (q + 1) x = x)
    (hperm : ∀ f : A → R, sum (toSemi K) f els = sum (toSemi K) (fun x => f (τ x)) els) :
    sum (toSemi K) (fun x => K.add K.one (K.neg (fx K dec τ x))) els
      = sum (toSemi K) (fun _ => sum (toSemi K) (fun x => K.mul (K.add K.one (K.neg (fx K dec τ x))) (Ls K τ code q x)) els) (rng (q + 1)) := by
  have fixit : ∀ y : A, τ y = y → ∀ k, it τ k y = y := by
    intro y hy k; induction k with
    | zero => rfl
    | succ k ih => show τ (it τ k y) = y; rw [ih, hy]
  have hft : ∀ x, fx K dec τ (τ x) = fx K dec τ x := by
    intro x; unfold fx
    rw [@LibGS.decide_congr (τ (τ x) = τ x) (τ x = x) (dec _ _) (dec _ _)
      (fun h => by
        have e1 : it τ q (τ x) = τ x := fixit (τ x) h q
        have e2 : it τ q (τ x) = x := by rw [it_comm]; exact hper x
        exact (e2.symm.trans e1).symm)
      (fun h => by rw [h, h])]
  refine orbit_gen K τ code q els hinj hper hperm (fun x => K.add K.one (K.neg (fx K dec τ x)))
    (fun x => by show K.add K.one (K.neg (fx K dec τ (τ x))) = _; rw [hft x]) (fun x d h0 hd e => ?_) dec
  have ht : τ x = x := LibOrbitPrime.prime_noper τ x (q + 1) hpr (hper x) d h0 hd e
  unfold fx; rw [@decide_eq_true _ (dec _ _) ht]; show K.add K.one (K.neg K.one) = K.zero; lib_ring

/-- **Integers: |X| − |Fix τ| = p·c.** -/
theorem fix_cong_int (dec : DecidableEq A) (τ : A → A) (code : A → Nat) (q : Nat) (els : List A)
    (hpr : ∀ d, d ∣ q + 1 → d = 1 ∨ d = q + 1)
    (hinj : ∀ u v, code u = code v → u = v) (hper : ∀ x, it τ (q + 1) x = x)
    (hperm : ∀ f : A → Int, sum (toSemi LibInt.intR) f els = sum (toSemi LibInt.intR) (fun x => f (τ x)) els) :
    ∃ c : Int, sum (toSemi LibInt.intR) (fun x => LibInt.intR.add LibInt.intR.one (LibInt.intR.neg (fx LibInt.intR dec τ x))) els
      = Int.ofNat (q + 1) * c :=
  ⟨_, (fix_cong LibInt.intR dec τ code q els hpr hinj hper hperm).trans (LibOrbitCount.sum_const_int (q + 1) _)⟩

end LibFixCong

#print axioms LibFixCong.grp_count_int
#print axioms LibFixCong.fix_cong
#print axioms LibFixCong.fix_cong_int
