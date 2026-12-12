/-
  lang/CubicDup — T43, cycle 237: cubic duplication J(χ, ρ) = χ(4) J(χ, χ) and the traces of y² = x³ + D through J.

  p = 6n + 7. #{x² = a} = 1 + ρ(a); with 4t(1 − t) = 1 − (2t − 1)²: χ(4)J(χ,χ) = Σ_s χ(1 − s²) = Σ_v (1 + ρ(v))χ(1 − v) = J(ρ, χ).
      cubic_dup     J(χ, ρ) = χ(4) J
      sextic_J      Σ_x ρ(x³ + D) = ρ(D) Tr(χ(−4D) J)       (D ≠ 0; a_p(y² = x³ + D) = −ρ(D) Tr χ(−4D)J)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CubicSextic

namespace CubicDup

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm FermatCubic CubicSextic
open LibRing (castZ castN)

variable (n : Nat)

theorem sq_root (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (a : Zp (6 * n + 5 + 1)) (ha0 : a ≠ (ring (6 * n + 5 + 1)).zero) (ha : pw (ring (6 * n + 5 + 1)) a (3 * n + 3) = (ring (6 * n + 5 + 1)).one) : ∃ c, (ring (6 * n + 5 + 1)).mul c c = a := by
  match PrimRoot.primitive_root (6 * n + 5) hpr with
  | ⟨g, hg⟩ =>
    match DLog.mem_pows (6 * n + 5) g a _ (DLog.every_unit (6 * n + 5) hpr g hg a ha0) with
    | ⟨k, _, hk⟩ =>
      have h1 : pw (ring (6 * n + 5 + 1)) g (k * (3 * n + 3)) = (ring (6 * n + 5 + 1)).one := by rw [← TwoPower.pwpow, ← hk, ha]
      match hg.2 _ h1 with
      | ⟨c, hc⟩ =>
        have h3 : k = 2 * c := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ (3 * n + 2))
          rw [hc]; lib_nat
        refine ⟨pw (ring (6 * n + 5 + 1)) g c, ?_⟩
        rw [hk, h3, show 2 * c = c * 2 by lib_nat, ← TwoPower.pwpow]
        show _ = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one _) _
        lib_ring

def mtwo : Zp (6 * n + 5 + 1) := (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one (ring (6 * n + 5 + 1)).one

theorem two_roots (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) (x : Zp (6 * n + 5 + 1)) :
    delta (Cyclo3.cyc3 LibInt.intR) ((ring (6 * n + 5 + 1)).mul x x) ((ring (6 * n + 5 + 1)).mul c c) = (Cyclo3.cyc3 LibInt.intR).add (delta (Cyclo3.cyc3 LibInt.intR) x c) (delta (Cyclo3.cyc3 LibInt.intR) x ((ring (6 * n + 5 + 1)).neg c)) := by
  have d : c ≠ (ring (6 * n + 5 + 1)).neg c := fun e => hc (by
    have e2 : (ring (6 * n + 5 + 1)).mul (mtwo n) c = (ring (6 * n + 5 + 1)).zero := by
      calc (ring (6 * n + 5 + 1)).mul (mtwo n) c = (ring (6 * n + 5 + 1)).add c c := by unfold mtwo; lib_ring
        _ = (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg c) := congrArg ((ring (6 * n + 5 + 1)).add c) e
        _ = (ring (6 * n + 5 + 1)).zero := by lib_ring
    exact cancel n hpr _ _ (CubicSextic.two_ne n) e2)
  unfold delta
  by_cases hx : (ring (6 * n + 5 + 1)).mul x x = (ring (6 * n + 5 + 1)).mul c c
  · rw [ite_pos' _ _ hx]
    have e : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add x ((ring (6 * n + 5 + 1)).neg c)) ((ring (6 * n + 5 + 1)).add x c) = (ring (6 * n + 5 + 1)).zero := by
      rw [show (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add x ((ring (6 * n + 5 + 1)).neg c)) ((ring (6 * n + 5 + 1)).add x c) = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul x x) ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul c c)) by lib_ring, hx]; lib_ring
    cases nozd (6 * n + 5) hpr _ _ e with
    | inl h =>
      have ex : x = c := eq_of_sub n _ _ h
      rw [ite_pos' _ _ ex, ite_neg' _ _ (by rw [ex]; exact d)]; lib_ring
    | inr h =>
      have ex : x = (ring (6 * n + 5 + 1)).neg c := by calc x = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add x c) ((ring (6 * n + 5 + 1)).neg c) := by lib_ring
                                      _ = (ring (6 * n + 5 + 1)).neg c := by rw [h]; lib_ring
      rw [ite_neg' _ _ (by rw [ex]; exact fun e => d e.symm), ite_pos' _ _ ex]; lib_ring
  · rw [ite_neg' _ _ hx, ite_neg' _ _ (fun e => hx (by rw [e])), ite_neg' _ _ (fun e => hx (by rw [e]; lib_ring))]; lib_ring

theorem rho3_sq (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (y : Zp (6 * n + 5 + 1)) (hy : y ≠ (ring (6 * n + 5 + 1)).zero) : rho3 n ((ring (6 * n + 5 + 1)).mul y y) = (Cyclo3.cyc3 LibInt.intR).one := by
  rw [rho3_mul n hpr]
  rcases rho3_val n hpr y hy with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl

/-- **#{x : x² = a} = 1 + ρ(a).** -/
theorem sq_count (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (a : Zp (6 * n + 5 + 1)) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun x => delta (Cyclo3.cyc3 LibInt.intR) ((ring (6 * n + 5 + 1)).mul x x) a) (LL n) = (Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (rho3 n a) := by
  by_cases ha : a = (ring (6 * n + 5 + 1)).zero
  · rw [ha, sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun x => delta (Cyclo3.cyc3 LibInt.intR) x (ring (6 * n + 5 + 1)).zero) (fun x => by
      unfold delta
      by_cases hx : x = (ring (6 * n + 5 + 1)).zero
      · rw [ite_pos' _ _ hx, ite_pos' _ _ (by rw [hx]; lib_ring)]
      · rw [ite_neg' _ _ hx, ite_neg' _ _ (fun e => hx (by
          cases nozd (6 * n + 5) hpr _ _ e with
          | inl h => exact h
          | inr h => exact h))]), show sumK (Cyclo3.cyc3 LibInt.intR) (fun x => delta (Cyclo3.cyc3 LibInt.intR) x (ring (6 * n + 5 + 1)).zero) (LL n) = (Cyclo3.cyc3 LibInt.intR).one from CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR) (ring (6 * n + 5 + 1)).zero, rho3_zero]; show (Cyclo3.cyc3 LibInt.intR).one = (Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).zero; lib_ring
  · rcases rho3_val n hpr a ha with ⟨ep, e⟩ | ⟨_, e⟩
    · match sq_root n hpr a ha ep with
      | ⟨c, hc⟩ =>
        have hc0 : c ≠ (ring (6 * n + 5 + 1)).zero := fun e0 => ha (by rw [← hc, e0]; lib_ring)
        rw [← hc, sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun x => two_roots n hpr c hc0 x), sumK_add, show sumK (Cyclo3.cyc3 LibInt.intR) (fun x => delta (Cyclo3.cyc3 LibInt.intR) x c) (LL n) = (Cyclo3.cyc3 LibInt.intR).one from CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR) c,
          show sumK (Cyclo3.cyc3 LibInt.intR) (fun x => delta (Cyclo3.cyc3 LibInt.intR) x ((ring (6 * n + 5 + 1)).neg c)) (LL n) = (Cyclo3.cyc3 LibInt.intR).one from CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR) ((ring (6 * n + 5 + 1)).neg c), hc, e]; rfl
    · have hz : ∀ x, delta (Cyclo3.cyc3 LibInt.intR) ((ring (6 * n + 5 + 1)).mul x x) a = (Cyclo3.cyc3 LibInt.intR).zero := fun x => by
        unfold delta
        rw [ite_neg' _ _ (fun ex => by
          have hx0 : x ≠ (ring (6 * n + 5 + 1)).zero := fun e0 => ha (by rw [← ex, e0]; lib_ring)
          have h1 := rho3_sq n hpr x hx0
          rw [ex, e] at h1
          exact absurd (congrArg Prod.fst h1) (fun e' => Int.noConfusion e'))]
      rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ hz, HeckePrime.zsumR (Cyclo3.cyc3 LibInt.intR), e]; rfl

def hf : Zp (6 * n + 5 + 1) := mk (6 * n + 5 + 1) (3 * n + 4)

theorem hh : (ring (6 * n + 5 + 1)).add (hf n) (hf n) = (ring (6 * n + 5 + 1)).one := Subtype.ext (by
  show md (6 * n + 5 + 1) (md (6 * n + 5 + 1) (3 * n + 4) + md (6 * n + 5 + 1) (3 * n + 4)) = md (6 * n + 5 + 1) 1
  rw [← md_add2, show 3 * n + 4 + (3 * n + 4) = 1 + (6 * n + 5 + 1 + 1) by lib_nat, md_add_p])

def sh (t : Zp (6 * n + 5 + 1)) : Zp (6 * n + 5 + 1) := (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add t t) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)
def shi (u : Zp (6 * n + 5 + 1)) : Zp (6 * n + 5 + 1) := (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add u (ring (6 * n + 5 + 1)).one) (hf n)

theorem sh_shi (u : Zp (6 * n + 5 + 1)) : sh n (shi n u) = u := by
  unfold sh shi
  calc _ = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add u (ring (6 * n + 5 + 1)).one) ((ring (6 * n + 5 + 1)).add (hf n) (hf n))) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) := by lib_ring
    _ = u := by rw [hh]; lib_ring

theorem shi_sh (t : Zp (6 * n + 5 + 1)) : shi n (sh n t) = t := by
  unfold sh shi
  calc _ = (ring (6 * n + 5 + 1)).mul t ((ring (6 * n + 5 + 1)).add (hf n) (hf n)) := by lib_ring
    _ = t := by rw [hh]; lib_ring

theorem four_id (t : Zp (6 * n + 5 + 1)) : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (mtwo n) (mtwo n)) ((ring (6 * n + 5 + 1)).mul t (om1 n t)) = om1 n ((ring (6 * n + 5 + 1)).mul (sh n t) (sh n t)) := by
  unfold mtwo om1 sh; lib_ring

theorem om1_om1 (t : Zp (6 * n + 5 + 1)) : om1 n (om1 n t) = t := by unfold om1; lib_ring

/-- **Cubic duplication**: J(χ, ρ) = χ(4) J(χ, χ). -/
theorem cubic_dup (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) :
    Kx n w = (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).mul (mtwo n) (mtwo n))) (J n w) := by
  have eA : (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).mul (mtwo n) (mtwo n))) (J n w) = sumK (Cyclo3.cyc3 LibInt.intR) (fun s => chi3 n w (om1 n ((ring (6 * n + 5 + 1)).mul s s))) (LL n) := by
    rw [show J n w = sumK (Cyclo3.cyc3 LibInt.intR) (fun t => chi3 n w ((ring (6 * n + 5 + 1)).mul t (om1 n t))) (LL n) from sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun t => (chi3_mul n hpr w hw1 hw3 t (om1 n t)).symm) _, mul_sumK]
    rw [← FiniteRecChain.reindex (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (sh n) (shi n) (shi_sh n) (sh_shi n) (fun s => chi3 n w (om1 n ((ring (6 * n + 5 + 1)).mul s s)))]
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun t => by rw [← chi3_mul n hpr w hw1 hw3, four_id]) _
  have eB : sumK (Cyclo3.cyc3 LibInt.intR) (fun s => chi3 n w (om1 n ((ring (6 * n + 5 + 1)).mul s s))) (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) (fun v => (Cyclo3.cyc3 LibInt.intR).mul (sumK (Cyclo3.cyc3 LibInt.intR) (fun s => delta (Cyclo3.cyc3 LibInt.intR) ((ring (6 * n + 5 + 1)).mul s s) v) (LL n)) (chi3 n w (om1 n v))) (LL n) := by
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun s => sumK (Cyclo3.cyc3 LibInt.intR) (fun v => (Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) v ((ring (6 * n + 5 + 1)).mul s s)) (chi3 n w (om1 n v))) (LL n))
      (fun s => (FiniteRecChain.pick (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (fun v => chi3 n w (om1 n v)) _).symm), sumK_swap]
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun v => by
      rw [sumK_mul]; exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun s => by rw [delta_symm]) _) _
  have eC : sumK (Cyclo3.cyc3 LibInt.intR) (fun v => (Cyclo3.cyc3 LibInt.intR).mul (sumK (Cyclo3.cyc3 LibInt.intR) (fun s => delta (Cyclo3.cyc3 LibInt.intR) ((ring (6 * n + 5 + 1)).mul s s) v) (LL n)) (chi3 n w (om1 n v))) (LL n) = Kx n w := by
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun v => (Cyclo3.cyc3 LibInt.intR).add (chi3 n w (om1 n v)) ((Cyclo3.cyc3 LibInt.intR).mul (rho3 n v) (chi3 n w (om1 n v)))) (fun v => by rw [sq_count n hpr]; lib_ring), sumK_add]
    have e0 : sumK (Cyclo3.cyc3 LibInt.intR) (fun v => chi3 n w (om1 n v)) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := by
      rw [FiniteRecChain.reindex (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (om1 n) (om1 n) (om1_om1 n) (om1_om1 n) (chi3 n w)]
      exact chi3_sum n hpr w hw1 hw3
    rw [e0]; unfold Kx
    rw [← FiniteRecChain.reindex (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (om1 n) (om1 n) (om1_om1 n) (om1_om1 n) (fun t => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w t) (rho3 n (om1 n t)))]
    show _ = sumK (Cyclo3.cyc3 LibInt.intR) (fun t => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w (om1 n t)) (rho3 n (om1 n (om1 n t)))) (LL n)
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) (fun t => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w (om1 n t)) (rho3 n (om1 n (om1 n t)))) (fun t => (Cyclo3.cyc3 LibInt.intR).mul (rho3 n t) (chi3 n w (om1 n t))) (fun t => by rw [om1_om1]; exact (Cyclo3.cyc3 LibInt.intR).mul_comm _ _)]
    lib_ring
  rw [eA, eB, eC]

/-- **a_p of y² = x³ + D through J**: Σ_x ρ(x³ + D) = ρ(D) Tr(χ(−4D) J). -/
theorem sextic_J (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (D : Zp (6 * n + 5 + 1)) (hD : D ≠ (ring (6 * n + 5 + 1)).zero) :
    Sx n D = (Cyclo3.cyc3 LibInt.intR).mul (rho3 n D) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (mtwo n) (mtwo n)) D))) (J n w)) (cconj ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (mtwo n) (mtwo n)) D))) (J n w)))) := by
  rw [sextic_sum n hpr w hw1 hw3 D hD, cubic_dup n hpr w hw1 hw3,
    show (ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (mtwo n) (mtwo n)) D) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).neg D) ((ring (6 * n + 5 + 1)).mul (mtwo n) (mtwo n)) by lib_ring, chi3_mul n hpr w hw1 hw3 ((ring (6 * n + 5 + 1)).neg D) ((ring (6 * n + 5 + 1)).mul (mtwo n) (mtwo n))]
  repeat rw [cconj_mul]
  lib_ring

end CubicDup
#print axioms CubicDup.sq_root
#print axioms CubicDup.two_roots
#print axioms CubicDup.rho3_sq
#print axioms CubicDup.sq_count
#print axioms CubicDup.hh
#print axioms CubicDup.sh_shi
#print axioms CubicDup.shi_sh
#print axioms CubicDup.four_id
#print axioms CubicDup.om1_om1
#print axioms CubicDup.cubic_dup
#print axioms CubicDup.sextic_J
