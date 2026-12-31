/-
  lib/EtaLevel11All.lean — T46 shared library (G2052): the level-11 eta product in its natural truncation
  Π_{n≤N}(1−qⁿ)² Π_{n≤M}(1−q^{11n})² has the same first 20 coefficients for every N ≥ 20 and M ≥ 1
  (factor reordering by LibConvAssoc.prodF_mid).

    eStep_append    eStep d s (a + b) = eStep d s a ++ eStep d (s + a) b
    append_assoc'   (l₁ ++ l₂) ++ l₃ = l₁ ++ (l₂ ++ l₃)   (by recursion, axiom-free)
    level11_all     [q^t] Π_{n≤20+k}(1−qⁿ)² Π_{n≤1+m}(1−q^{11n})² = (1, −2, −1, 2, 1, 2, −2, 0, −2, −2, 1, −2, 4, 4, −1, −4, −2, 4, 0, 2)_t, t < 20
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EtaLevel11
import lib.ConvAssoc

namespace LibEtaLevel11All
open DetChain LibRing LibConvTrunc LibConvProd LibConvList LibConvEuler LibEtaLevel11 LibConvAssoc

theorem eStep_append (d s a : Nat) : ∀ b, eStep d s (a + b) = eStep d s a ++ eStep d (s + a) b := by
  induction a generalizing s with
  | zero => intro b; rw [Nat.zero_add, Nat.add_zero]; rfl
  | succ a ih =>
    intro b
    rw [Nat.succ_add]
    show (d * s, -1) :: eStep d (s + 1) (a + b) = (d * s, -1) :: (eStep d (s + 1) a ++ eStep d (s + (a + 1)) b)
    rw [ih (s + 1) b, show s + 1 + a = s + (a + 1) by lib_nat]

theorem append_assoc' {A : Type} : ∀ (l1 l2 l3 : List A), (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3)
  | [], _, _ => rfl
  | x :: l1, l2, l3 => congrArg (List.cons x) (append_assoc' l1 l2 l3)

theorem allGt_app {T : Nat} : ∀ {a b : List (Nat × Int)}, AllGt T a → AllGt T b → AllGt T (a ++ b)
  | [], _, _, hb => hb
  | _ :: _, _, ha, hb => ⟨ha.1, allGt_app ha.2 hb⟩

/-- **Level-11 eta product, natural truncation, all N ≥ 20, M ≥ 1.** -/
theorem level11_all (k m t : Nat) (ht : t < 20) :
    prodF LibInt.intR (nthD [1]) (eStep 1 1 (20 + k) ++ eStep 1 1 (20 + k) ++ eStep 11 1 (1 + m) ++ eStep 11 1 (1 + m)) t
      = nthD c11 t := by
  have hX : AllGt 19 (eStep 1 (1 + 20) k) := allGt_eStep 19 1 k (1 + 20) (by decide)
  have hY : AllGt 19 (eStep 11 (1 + 1) m) := allGt_eStep 19 11 m (1 + 1) (by decide)
  rw [eStep_append 1 1 20 k, eStep_append 11 1 1 m]
  generalize eStep 1 (1 + 20) k = X at hX ⊢
  generalize eStep 11 (1 + 1) m = Y at hY ⊢
  repeat rw [append_assoc']
  rw [prodF_mid LibInt.intR (eStep 1 1 20) X]
  repeat rw [append_assoc']
  rw [← append_assoc' (eStep 1 1 20) (eStep 1 1 20), prodF_mid LibInt.intR (eStep 1 1 20 ++ eStep 1 1 20) X]
  repeat rw [append_assoc']
  rw [← append_assoc' (eStep 1 1 20) (eStep 1 1 20), ← append_assoc' (eStep 1 1 20 ++ eStep 1 1 20) (eStep 11 1 1),
    prodF_mid LibInt.intR (eStep 1 1 20 ++ eStep 1 1 20 ++ eStep 11 1 1) Y]
  repeat rw [append_assoc']
  rw [← append_assoc' (eStep 1 1 20) (eStep 1 1 20), ← append_assoc' (eStep 1 1 20 ++ eStep 1 1 20) (eStep 11 1 1),
    ← append_assoc' (eStep 1 1 20 ++ eStep 1 1 20 ++ eStep 11 1 1) (eStep 11 1 1),
    prodF_mid LibInt.intR (eStep 1 1 20 ++ eStep 1 1 20 ++ eStep 11 1 1 ++ eStep 11 1 1) Y]
  repeat rw [append_assoc']
  have h := level11_coef (X ++ (X ++ (Y ++ Y))) (allGt_app hX (allGt_app hX (allGt_app hY hY))) t ht
  unfold lvl11 at h
  repeat rw [append_assoc'] at h
  exact h

end LibEtaLevel11All

#print axioms LibEtaLevel11All.eStep_append
#print axioms LibEtaLevel11All.level11_all

#print axioms LibEtaLevel11All.append_assoc'
#print axioms LibEtaLevel11All.allGt_app
