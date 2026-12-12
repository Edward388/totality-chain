/-
  lang/FermatQuartic — T43, cycle 232: points on the Fermat quartic x⁴ + y⁴ = 1 over 𝔽_p, p ≡ 1 (mod 4).

  N(a) = #{x : x⁴ = a} = 1 + χ(a) + ρ(a) + χ̄(a) (fourth roots c, cι, −c, −cι), and Σ_{a+b=1} N(a)N(b) is a sum of Jacobi sums:
  J(χ,χ) + J(χ̄,χ̄) + J(ρ,ρ) + 2J(χ,χ̄) + 2J(ρ,χ) + 2J(ρ,χ̄), with J(ρ,ρ) = −1, J(χ,χ̄) = −χ(−1) and (QuartDup) J(ρ,χ) = χ(−1)J:
      fermat_quartic   #{x⁴ + y⁴ = 1} = p − 1 − 2χ(−1) + (2 + 4χ(−1)) a,   J = a + bi
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.QuartDup

namespace FermatQuartic

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar QuartJacobi QuartPrimary QuartDup
open LibRing (castZ castN)

variable (n : Nat)

def q4 (x : Zp (4 * n + 3 + 1)) : Zp (4 * n + 3 + 1) := (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul x x) ((ring (4 * n + 3 + 1)).mul x x)

theorem q4_mul (x y : Zp (4 * n + 3 + 1)) : q4 n ((ring (4 * n + 3 + 1)).mul x y) = (ring (4 * n + 3 + 1)).mul (q4 n x) (q4 n y) := by unfold q4; lib_ring

/-- a^{(p−1)/4} = 1, a ≠ 0 ⇒ a is a fourth power. -/
theorem q4_root (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (a : Zp (4 * n + 3 + 1)) (ha0 : a ≠ (ring (4 * n + 3 + 1)).zero) (ha : pw (ring (4 * n + 3 + 1)) a (n + 1) = (ring (4 * n + 3 + 1)).one) : ∃ c, q4 n c = a := by
  match PrimRoot.primitive_root (4 * n + 3) hpr with
  | ⟨g, hg⟩ =>
    match DLog.mem_pows (4 * n + 3) g a _ (DLog.every_unit (4 * n + 3) hpr g hg a ha0) with
    | ⟨k, _, hk⟩ =>
      have h1 : pw (ring (4 * n + 3 + 1)) g (k * (n + 1)) = (ring (4 * n + 3 + 1)).one := by rw [← TwoPower.pwpow, ← hk, ha]
      match hg.2 _ h1 with
      | ⟨c, hc⟩ =>
        have h3 : k = 4 * c := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ n)
          rw [hc]; lib_nat
        refine ⟨pw (ring (4 * n + 3 + 1)) g c, ?_⟩
        rw [hk, h3, show 4 * c = c * 4 by lib_nat, ← TwoPower.pwpow]
        show _ = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (ring (4 * n + 3 + 1)).one _) _) _) _
        unfold q4; lib_ring

theorem cancelK (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (a b : Zp (4 * n + 3 + 1)) (ha : a ≠ (ring (4 * n + 3 + 1)).zero) (h : (ring (4 * n + 3 + 1)).mul a b = (ring (4 * n + 3 + 1)).zero) : b = (ring (4 * n + 3 + 1)).zero := by
  cases nozd (4 * n + 3) hpr _ _ h with
  | inl e => exact absurd e ha
  | inr e => exact e

theorem eq_of_sub' (x y : Zp (4 * n + 3 + 1)) (h : (ring (4 * n + 3 + 1)).add x ((ring (4 * n + 3 + 1)).neg y) = (ring (4 * n + 3 + 1)).zero) : x = y := by
  calc x = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add x ((ring (4 * n + 3 + 1)).neg y)) y := by lib_ring
    _ = y := by rw [h]; lib_ring

/-- the four fourth roots of c⁴. -/
theorem four_roots (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) (x : Zp (4 * n + 3 + 1)) :
    delta (Cyclo4.cyc4 LibInt.intR) (q4 n x) (q4 n c) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (delta (Cyclo4.cyc4 LibInt.intR) x c) (delta (Cyclo4.cyc4 LibInt.intR) x ((ring (4 * n + 3 + 1)).mul c ι))) (delta (Cyclo4.cyc4 LibInt.intR) x ((ring (4 * n + 3 + 1)).neg c))) (delta (Cyclo4.cyc4 LibInt.intR) x ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c ι))) := by
  have two : (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).zero := mtwo_ne n
  have hi0 : ι ≠ (ring (4 * n + 3 + 1)).zero := fun e => by
    have : (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).zero := by rw [← hi, e]; lib_ring
    exact PowerSum.one_ne_zero' (4 * n + 3) (by calc (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by lib_ring
                                                  _ = (ring (4 * n + 3 + 1)).zero := by rw [this]; lib_ring)
  -- distinctness: u ≠ v whenever u − v = c·(unit)
  have dist : ∀ u : Zp (4 * n + 3 + 1), u ≠ (ring (4 * n + 3 + 1)).zero → ∀ y z : Zp (4 * n + 3 + 1), (ring (4 * n + 3 + 1)).add y ((ring (4 * n + 3 + 1)).neg z) = (ring (4 * n + 3 + 1)).mul c u → y ≠ z := fun u hu y z e eq => by
    rw [eq, show (ring (4 * n + 3 + 1)).add z ((ring (4 * n + 3 + 1)).neg z) = (ring (4 * n + 3 + 1)).zero by lib_ring] at e
    exact hu (cancelK n hpr c u hc e.symm)
  have u1 : (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ((ring (4 * n + 3 + 1)).neg ι) ≠ (ring (4 * n + 3 + 1)).zero := fun e => by
    have : ι = (ring (4 * n + 3 + 1)).one := (eq_of_sub' n _ _ e).symm
    rw [this] at hi
    exact two (by calc (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).mul (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one) (ring (4 * n + 3 + 1)).one := by lib_ring
                  _ = (ring (4 * n + 3 + 1)).zero := by rw [hi]; lib_ring)
  have u2 : (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ι ≠ (ring (4 * n + 3 + 1)).zero := fun e => by
    have : ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one := by calc ι = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ι) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by lib_ring
                                          _ = _ := by rw [e]; lib_ring
    rw [this] at hi
    exact two (by calc (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (ring (4 * n + 3 + 1)).one := by lib_ring
                  _ = (ring (4 * n + 3 + 1)).zero := by rw [hi]; lib_ring)
  have d12 : c ≠ (ring (4 * n + 3 + 1)).mul c ι := dist _ u1 _ _ (by lib_ring)
  have d13 : c ≠ (ring (4 * n + 3 + 1)).neg c := dist _ two _ _ (by lib_ring)
  have d14 : c ≠ (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c ι) := dist _ u2 _ _ (by lib_ring)
  have d23 : (ring (4 * n + 3 + 1)).mul c ι ≠ (ring (4 * n + 3 + 1)).neg c := dist _ u2 _ _ (by lib_ring)
  have d24 : (ring (4 * n + 3 + 1)).mul c ι ≠ (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c ι) := dist ((ring (4 * n + 3 + 1)).add ι ι) (fun e => hi0 (cancelK n hpr _ ι two (by rw [show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one) ι = (ring (4 * n + 3 + 1)).add ι ι by lib_ring]; exact e))) _ _ (by lib_ring)
  have u3 : (ring (4 * n + 3 + 1)).add ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ≠ (ring (4 * n + 3 + 1)).zero := fun (e : (ring (4 * n + 3 + 1)).add ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (ring (4 * n + 3 + 1)).zero) => u1 (by
    calc (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ((ring (4 * n + 3 + 1)).neg ι) = (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).add ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) := by lib_ring
      _ = (ring (4 * n + 3 + 1)).zero := by rw [e]; lib_ring)
  have d34 : (ring (4 * n + 3 + 1)).neg c ≠ (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c ι) := dist _ u3 _ _ (by lib_ring)
  have r2 : q4 n ((ring (4 * n + 3 + 1)).mul c ι) = q4 n c := by
    unfold q4; rw [show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul c ι) ((ring (4 * n + 3 + 1)).mul c ι)) ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul c ι) ((ring (4 * n + 3 + 1)).mul c ι)) = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul c c) ((ring (4 * n + 3 + 1)).mul c c)) ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ι ι) ((ring (4 * n + 3 + 1)).mul ι ι)) by lib_ring, hi]; lib_ring
  have r3 : q4 n ((ring (4 * n + 3 + 1)).neg c) = q4 n c := by unfold q4; lib_ring
  have r4 : q4 n ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c ι)) = q4 n c := by
    rw [show q4 n ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c ι)) = q4 n ((ring (4 * n + 3 + 1)).mul c ι) by unfold q4; lib_ring, r2]
  unfold delta
  by_cases hx : q4 n x = q4 n c
  · rw [ite_pos' _ _ hx]
    -- (x − c)(x + c)(x − cι)(x + cι) = x⁴ − c⁴ = 0
    have e : (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add x ((ring (4 * n + 3 + 1)).neg c)) ((ring (4 * n + 3 + 1)).add x c)) ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add x ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c ι))) ((ring (4 * n + 3 + 1)).add x ((ring (4 * n + 3 + 1)).mul c ι))) = (ring (4 * n + 3 + 1)).zero := by
      calc _ = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add (q4 n x) ((ring (4 * n + 3 + 1)).neg (q4 n c))) ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul c c) ((ring (4 * n + 3 + 1)).mul c c)) ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul x x) ((ring (4 * n + 3 + 1)).mul c c)))) ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one ((ring (4 * n + 3 + 1)).mul ι ι))) := by unfold q4; lib_ring
        _ = (ring (4 * n + 3 + 1)).zero := by rw [hx, hi]; lib_ring
    cases nozd (4 * n + 3) hpr _ _ e with
    | inl e1 =>
      cases nozd (4 * n + 3) hpr _ _ e1 with
      | inl e2 =>
        have ex := eq_of_sub' n _ _ e2
        rw [ite_pos' _ _ ex, ite_neg' _ _ (by rw [ex]; exact d12), ite_neg' _ _ (by rw [ex]; exact d13), ite_neg' _ _ (by rw [ex]; exact d14)]; lib_ring
      | inr e2 =>
        have ex : x = (ring (4 * n + 3 + 1)).neg c := eq_of_sub' n _ _ (by rw [show (ring (4 * n + 3 + 1)).add x ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).neg c)) = (ring (4 * n + 3 + 1)).add x c by lib_ring]; exact e2)
        rw [ite_neg' _ _ (by rw [ex]; exact fun e => d13 e.symm), ite_neg' _ _ (by rw [ex]; exact fun e => d23 e.symm), ite_pos' _ _ ex, ite_neg' _ _ (by rw [ex]; exact d34)]; lib_ring
    | inr e1 =>
      cases nozd (4 * n + 3) hpr _ _ e1 with
      | inl e2 =>
        have ex := eq_of_sub' n _ _ e2
        rw [ite_neg' _ _ (by rw [ex]; exact fun e => d12 e.symm), ite_pos' _ _ ex, ite_neg' _ _ (by rw [ex]; exact d23), ite_neg' _ _ (by rw [ex]; exact d24)]; lib_ring
      | inr e2 =>
        have ex : x = (ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c ι) := eq_of_sub' n _ _ (by rw [show (ring (4 * n + 3 + 1)).add x ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c ι))) = (ring (4 * n + 3 + 1)).add x ((ring (4 * n + 3 + 1)).mul c ι) by lib_ring]; exact e2)
        rw [ite_neg' _ _ (by rw [ex]; exact fun e => d14 e.symm), ite_neg' _ _ (by rw [ex]; exact fun e => d24 e.symm), ite_neg' _ _ (by rw [ex]; exact fun e => d34 e.symm), ite_pos' _ _ ex]; lib_ring
  · rw [ite_neg' _ _ hx, ite_neg' _ _ (fun e => hx (by rw [e])), ite_neg' _ _ (fun e => hx (by rw [e, r2])),
      ite_neg' _ _ (fun e => hx (by rw [e, r3])), ite_neg' _ _ (fun e => hx (by rw [e, r4]))]; lib_ring

/-! ## N(a) = 1 + χ(a) + ρ(a) + χ̄(a) -/

def g4 (ι a : Zp (4 * n + 3 + 1)) : Int × Int := (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one (chi4 n ι a)) (rho n ι a)) (chib n ι a)

theorem chib_eq (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (a : Zp (4 * n + 3 + 1)) : chib n ι a = gconj (chi4 n ι a) := by
  unfold chib; exact chi_ivq n hpr ι hi a

theorem chi_q4 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) (hx : x ≠ (ring (4 * n + 3 + 1)).zero) : chi4 n ι (q4 n x) = (1, 0) := by
  unfold q4; rw [chi4_mul n hpr ι hi, chi4_mul n hpr ι hi]
  rcases ResidueCriterion.chi4_cases n ι x with e | e | e | e | e
  · exact absurd e (chi4_ne n hpr ι hi x hx)
  all_goals (rw [e]; rfl)

theorem q4_zero (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (x : Zp (4 * n + 3 + 1)) (h : q4 n x = (ring (4 * n + 3 + 1)).zero) : x = (ring (4 * n + 3 + 1)).zero := by
  unfold q4 at h
  cases nozd (4 * n + 3) hpr _ _ h with
  | inl e => cases nozd (4 * n + 3) hpr _ _ e with
    | inl e' => exact e'
    | inr e' => exact e'
  | inr e => cases nozd (4 * n + 3) hpr _ _ e with
    | inl e' => exact e'
    | inr e' => exact e'

theorem q4_count (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (a : Zp (4 * n + 3 + 1)) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun x => delta (Cyclo4.cyc4 LibInt.intR) (q4 n x) a) (LL n) = g4 n ι a := by
  unfold g4
  by_cases ha : a = (ring (4 * n + 3 + 1)).zero
  · rw [ha, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun x => delta (Cyclo4.cyc4 LibInt.intR) x (ring (4 * n + 3 + 1)).zero) (fun x => by
      unfold delta
      by_cases hx : x = (ring (4 * n + 3 + 1)).zero
      · rw [ite_pos' _ _ hx, ite_pos' _ _ (by rw [hx]; unfold q4; lib_ring)]
      · rw [ite_neg' _ _ hx, ite_neg' _ _ (fun e => hx (q4_zero n hpr x e))]),
      show sumK (Cyclo4.cyc4 LibInt.intR) (fun x => delta (Cyclo4.cyc4 LibInt.intR) x (ring (4 * n + 3 + 1)).zero) (LL n) = (Cyclo4.cyc4 LibInt.intR).one from CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR) (ring (4 * n + 3 + 1)).zero,
      chi4_zero, rho_zero, chib_zero]; rfl
  · rw [chib_eq n hpr ι hi]; unfold rho
    rcases ResidueCriterion.chi4_cases n ι a with e | e | e | e | e
    · exact absurd e (chi4_ne n hpr ι hi a ha)
    · match q4_root n hpr a ha (QuartDup.chi4_one_pw n ι a e) with
      | ⟨c, hc⟩ =>
        have hc0 : c ≠ (ring (4 * n + 3 + 1)).zero := fun e0 => ha (by rw [← hc, e0]; unfold q4; lib_ring)
        have hcomp : ∀ z, sumK (Cyclo4.cyc4 LibInt.intR) (fun x => delta (Cyclo4.cyc4 LibInt.intR) x z) (LL n) = (Cyclo4.cyc4 LibInt.intR).one := fun z => CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR) z
        rw [← hc, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun x => four_roots n hpr ι hi c hc0 x), sumK_add, sumK_add, sumK_add,
          hcomp c, hcomp ((ring (4 * n + 3 + 1)).mul c ι), hcomp ((ring (4 * n + 3 + 1)).neg c), hcomp ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c ι)), hc, e]; rfl
    all_goals
      have hz : ∀ x, delta (Cyclo4.cyc4 LibInt.intR) (q4 n x) a = (Cyclo4.cyc4 LibInt.intR).zero := fun x => by
        unfold delta
        rw [ite_neg' _ _ (fun ex => by
          have hx0 : x ≠ (ring (4 * n + 3 + 1)).zero := fun e0 => ha (by rw [← ex, e0]; unfold q4; lib_ring)
          have h1 := chi_q4 n hpr ι hi x hx0
          rw [ex, e] at h1
          first
          | exact absurd (congrArg Prod.fst h1) (fun e' => Nat.noConfusion (Int.ofNat.inj e'))
          | exact absurd (congrArg Prod.fst h1) (fun e' => Int.noConfusion e'))]
      rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ hz, HeckePrime.zsumR (Cyclo4.cyc4 LibInt.intR), e]; rfl

/-! ## the double sum -/

def Fq : Int × Int := sumK (Cyclo4.cyc4 LibInt.intR) (fun x => sumK (Cyclo4.cyc4 LibInt.intR) (fun y => delta (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).add (q4 n x) (q4 n y)) (ring (4 * n + 3 + 1)).one) (LL n)) (LL n)

theorem step1 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun y => delta (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).add (q4 n x) (q4 n y)) (ring (4 * n + 3 + 1)).one) (LL n) = g4 n ι (om n (q4 n x)) := by
  rw [← q4_count n hpr ι hi]
  exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun y => by
    unfold delta om
    by_cases h : (ring (4 * n + 3 + 1)).add (q4 n x) (q4 n y) = (ring (4 * n + 3 + 1)).one
    · rw [ite_pos' _ _ h, ite_pos' _ _ (by rw [← h]; lib_ring)]
    · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h (by rw [e]; lib_ring))]) _

theorem step2 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (hh : Zp (4 * n + 3 + 1) → Int × Int) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun x => hh (q4 n x)) (LL n) = sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (hh a)) (LL n) := by
  have e1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun x => hh (q4 n x)) (LL n) = sumK (Cyclo4.cyc4 LibInt.intR) (fun x => sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) a (q4 n x)) (hh a)) (LL n)) (LL n) :=
    sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun x => (FiniteRecChain.pick (Cyclo4.cyc4 LibInt.intR) _ (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) hh (q4 n x)).symm) _
  rw [e1, sumK_swap]
  exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by
    rw [← sumK_mul, ← q4_count n hpr ι hi a]
    exact congrArg (fun z => (Cyclo4.cyc4 LibInt.intR).mul z (hh a)) (sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun x => delta_symm (Cyclo4.cyc4 LibInt.intR) a (q4 n x)) _)) _

theorem refl_om (G : Zp (4 * n + 3 + 1) → Int × Int) : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => G (om n a)) (LL n) = sumK (Cyclo4.cyc4 LibInt.intR) G (LL n) :=
  FiniteRecChain.reindex (Cyclo4.cyc4 LibInt.intR) (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) (om n) (om n) (om_om n) (om_om n) G

theorem Fq_sum (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    Fq n = sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (g4 n ι (om n a))) (LL n) := by
  unfold Fq
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun x => step1 n hpr ι hi x)]
  exact step2 n hpr ι hi (fun a => g4 n ι (om n a))

/-! ## the sixteen character sums -/

theorem m1_real (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (1, 0) ∨ chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (-1, 0) := by
  have hs : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) = (Cyclo4.cyc4 LibInt.intR).one := by
    rw [← chi4_mul n hpr ι hi, show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (ring (4 * n + 3 + 1)).one by lib_ring]; exact chi_one n hpr ι hi
  rcases ResidueCriterion.chi4_cases n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) with e | e | e | e | e
  · rw [e] at hs; exact absurd (congrArg Prod.fst hs) (fun e' => Nat.noConfusion (Int.ofNat.inj e'))
  · exact Or.inl e
  · rw [e] at hs; exact absurd (congrArg Prod.fst hs) (fun e' => Int.noConfusion e')
  · exact Or.inr e
  · rw [e] at hs; exact absurd (congrArg Prod.fst hs) (fun e' => Int.noConfusion e')

theorem gconj_rho (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (x : Zp (4 * n + 3 + 1)) : gconj (rho n ι x) = rho n ι x := by
  by_cases hx : x = (ring (4 * n + 3 + 1)).zero
  · rw [hx, rho_zero]; rfl
  · rcases QuartPrimary.rho_real n hpr ι hi x hx with e | e <;> rw [e] <;> rfl

/-- J(χ, χ̄) = −χ(−1). -/
theorem T13 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chib n ι (om n a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one) := by
  rw [← FiniteRecChain.reindex (Cyclo4.cyc4 LibInt.intR) (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) (fun b => (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one b) (fun b => (ring (4 * n + 3 + 1)).add b ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (fun x => by lib_ring) (fun y => by lib_ring)]
  rw [← D_ne' n hpr (chi4 n ι) (chi4_mul n hpr ι hi) (chi_one n hpr ι hi) (chi4_zero n ι) (chi4_sum n hpr ι hi) (ring (4 * n + 3 + 1)).one (fun e => PowerSum.one_ne_zero' (4 * n + 3) e), mul_sumK]
  exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun b => by
    show (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one b)) (chib n ι (om n ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one b))) = _
    have hreal : gconj (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) = chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by
      rcases m1_real n hpr ι hi with e | e <;> rw [e] <;> rfl
    rw [show om n ((ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one b) = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) b by unfold om; lib_ring, chib_mul n hpr ι hi,
      chib_eq n hpr ι hi ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one), hreal]
    unfold chib; lib_ring) _

/-- **Fq as a combination of Jacobi sums.** -/
theorem Fq_C (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    Fq n = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Int.ofNat (4 * n + 3 + 1 + 1), 0) (Jq n (chi4 n ι))) (gconj (Jq n (chi4 n ι)))) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one))
      ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one)))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (J2 n ι) (J2 n ι)) ((Cyclo4.cyc4 LibInt.intR).add (gconj (J2 n ι)) (gconj (J2 n ι))))) := by
  rw [Fq_sum n hpr ι hi]
  have hexp : ∀ a, (Cyclo4.cyc4 LibInt.intR).mul (g4 n ι a) (g4 n ι (om n a)) =
      (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (chi4 n ι (om n a)) (rho n ι (om n a))) (chib n ι (om n a))))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add (chi4 n ι a) (rho n ι a)) (chib n ι a)))
        ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chi4 n ι (om n a))))
        ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (rho n ι (om n a))))
        ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chib n ι (om n a))))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chib n ι (om n a))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chi4 n ι (om n a)))))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (rho n ι (om n a))) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chi4 n ι (om n a)))))
        ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chib n ι (om n a))) ((Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (rho n ι (om n a)))) := fun a => by unfold g4; lib_ring
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ hexp]
  repeat rw [sumK_add]
  have S1 : sumK (Cyclo4.cyc4 LibInt.intR) (fun _ : Zp (4 * n + 3 + 1) => (Cyclo4.cyc4 LibInt.intR).one) (LL n) = (Int.ofNat (4 * n + 3 + 1 + 1), 0) := sum_oneq n _
  have SA : sumK (Cyclo4.cyc4 LibInt.intR) (chi4 n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := chi4_sum n hpr ι hi
  have SR : sumK (Cyclo4.cyc4 LibInt.intR) (rho n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := rho_sum n hpr ι hi
  have SB : sumK (Cyclo4.cyc4 LibInt.intR) (chib n ι) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := chib_sum n hpr ι hi
  have SA' : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => chi4 n ι (om n a)) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := (refl_om n _).trans SA
  have SR' : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => rho n ι (om n a)) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := (refl_om n _).trans SR
  have SB' : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => chib n ι (om n a)) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := (refl_om n _).trans SB
  have SAA : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (chi4 n ι (om n a))) (LL n) = Jq n (chi4 n ι) := rfl
  have SRR : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (rho n ι (om n a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one := J_rho n hpr ι hi
  have SBB : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chib n ι (om n a))) (LL n) = gconj (Jq n (chi4 n ι)) := Jb_conj n hpr ι hi
  have SAB := T13 n hpr ι hi
  have SBA : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (chi4 n ι (om n a))) (LL n) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).neg (Cyclo4.cyc4 LibInt.intR).one) := by
    rw [← SAB, ← refl_om n]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
  have SRA : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chi4 n ι (om n a))) (LL n) = J2 n ι := rfl
  have SAR : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι a) (rho n ι (om n a))) (LL n) = J2 n ι := by
    rw [← SRA, ← refl_om n]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
  have SRB : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι a) (chib n ι (om n a))) (LL n) = gconj (J2 n ι) := by
    unfold J2; rw [gconj_sum]
    exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [gconj_mul, gconj_rho n hpr ι hi, chib_eq n hpr ι hi]) _
  have SBR : sumK (Cyclo4.cyc4 LibInt.intR) (fun a => (Cyclo4.cyc4 LibInt.intR).mul (chib n ι a) (rho n ι (om n a))) (LL n) = gconj (J2 n ι) := by
    rw [← SRB, ← refl_om n]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun a => by rw [om_om]; exact (Cyclo4.cyc4 LibInt.intR).mul_comm _ _) _
  rw [S1, SA, SR, SB, SA', SR', SB', SAA, SRR, SBB, SAB, SBA, SAR, SRA, SRB, SBR]
  lib_ring

/-- **Points on the Fermat quartic**: #{x⁴ + y⁴ = 1} = p − 1 − 2s + (2 + 4s) a, s = χ(−1), J = a + bi. -/
theorem fermat_quartic (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    (Fq n).1 = Int.ofNat (4 * n + 3 + 1 + 1) - 1 - 2 * (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)).1 + (2 + 4 * (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)).1) * (Jq n (chi4 n ι)).1 := by
  have hd := QuartDup.quart_dup n hpr ι hi
  have hs : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) = (Cyclo4.cyc4 LibInt.intR).one := by
    rw [← chi4_mul n hpr ι hi, show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (ring (4 * n + 3 + 1)).one by lib_ring]; exact chi_one n hpr ι hi
  have hJ2 : J2 n ι = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι)) := by
    rw [hd]; calc J2 n ι = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (J2 n ι) := by rw [hs]; lib_ring
      _ = _ := by lib_ring
  rw [Fq_C n hpr ι hi, hJ2]
  generalize Jq n (chi4 n ι) = Jv
  have fa : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).add u v).1 = u.1 + v.1 := fun _ _ => rfl
  have fm : ∀ u v : Int × Int, ((Cyclo4.cyc4 LibInt.intR).mul u v).1 = u.1 * v.1 + -(u.2 * v.2) := fun _ _ => rfl
  have fg : ∀ u : Int × Int, (gconj u).1 = u.1 := fun _ => rfl
  have fn : ∀ u : Int × Int, ((Cyclo4.cyc4 LibInt.intR).neg u).1 = -u.1 := fun _ => rfl
  have fn2 : ∀ u : Int × Int, ((Cyclo4.cyc4 LibInt.intR).neg u).2 = -u.2 := fun _ => rfl
  have o1 : ((Cyclo4.cyc4 LibInt.intR).one).1 = 1 := rfl
  have o2 : ((Cyclo4.cyc4 LibInt.intR).one).2 = 0 := rfl
  repeat rw [fa]
  repeat rw [fm]
  repeat rw [fg]
  rw [fm, fn, fn2, o1, o2]
  rcases m1_real n hpr ι hi with e | e <;> rw [e]
  · show Int.ofNat (4 * n + 3 + 1 + 1) + Jv.1 + Jv.1 + -1 + ((1 * -1 + -(0 * -0) + (1 * -1 + -(0 * -0))) + (1 * Jv.1 + -(0 * Jv.2) + (1 * Jv.1 + -(0 * Jv.2)) + (1 * Jv.1 + -(0 * Jv.2) + (1 * Jv.1 + -(0 * Jv.2))))) = Int.ofNat (4 * n + 3 + 1 + 1) - 1 - 2 * 1 + (2 + 4 * 1) * Jv.1
    lib_int
  · show Int.ofNat (4 * n + 3 + 1 + 1) + Jv.1 + Jv.1 + -1 + ((-1 * -1 + -(0 * -0) + (-1 * -1 + -(0 * -0))) + (-1 * Jv.1 + -(0 * Jv.2) + (-1 * Jv.1 + -(0 * Jv.2)) + (-1 * Jv.1 + -(0 * Jv.2) + (-1 * Jv.1 + -(0 * Jv.2))))) = Int.ofNat (4 * n + 3 + 1 + 1) - 1 - 2 * -1 + (2 + 4 * -1) * Jv.1
    lib_int

end FermatQuartic

#print axioms FermatQuartic.q4_mul
#print axioms FermatQuartic.q4_root
#print axioms FermatQuartic.cancelK
#print axioms FermatQuartic.eq_of_sub'
#print axioms FermatQuartic.four_roots
#print axioms FermatQuartic.chib_eq
#print axioms FermatQuartic.chi_q4
#print axioms FermatQuartic.q4_zero
#print axioms FermatQuartic.q4_count
#print axioms FermatQuartic.step1
#print axioms FermatQuartic.step2
#print axioms FermatQuartic.refl_om
#print axioms FermatQuartic.Fq_sum
#print axioms FermatQuartic.m1_real
#print axioms FermatQuartic.gconj_rho
#print axioms FermatQuartic.T13
#print axioms FermatQuartic.Fq_C
#print axioms FermatQuartic.fermat_quartic
