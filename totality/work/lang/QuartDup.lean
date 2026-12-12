/-
  lang/QuartDup — T43, cycle 231: the duplication formula J(χ, χ) = χ(−1) J(ρ, χ) for the quartic character.

  p = 4n + 5, χ quartic, ρ = χ². #{x : x² = a} = 1 + ρ(a) (sq_root, two_roots, sq_count); with 4t(1 − t) = 1 − (2t − 1)² and the
  bijection t ↦ 2t − 1:  χ(4) J(χ, χ) = Σ_s χ(1 − s²) = Σ_v (1 + ρ(v)) χ(1 − v) = J(ρ, χ), and χ(4) = ρ(2) = χ(−1) = ±1:
      quart_dup    J(χ, χ) = χ(−1) · Σ_t ρ(t) χ(1 − t)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.QuartPrimary
import lang.HeckePrime

namespace QuartDup

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar QuartJacobi QuartPrimary
open LibRing (castZ castN)

variable (n : Nat)

/-- a^{(p−1)/2} = 1, a ≠ 0 ⇒ a is a square. -/
theorem sq_root (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (a : Zp (4 * n + 3 + 1)) (ha0 : a ≠ (ring (4 * n + 3 + 1)).zero) (ha : pw (ring (4 * n + 3 + 1)) a (2 * n + 2) = (ring (4 * n + 3 + 1)).one) : ∃ c, (ring (4 * n + 3 + 1)).mul c c = a := by
  match PrimRoot.primitive_root (4 * n + 3) hpr with
  | ⟨g, hg⟩ =>
    match DLog.mem_pows (4 * n + 3) g a _ (DLog.every_unit (4 * n + 3) hpr g hg a ha0) with
    | ⟨k, _, hk⟩ =>
      have h1 : pw (ring (4 * n + 3 + 1)) g (k * (2 * n + 2)) = (ring (4 * n + 3 + 1)).one := by rw [← TwoPower.pwpow, ← hk, ha]
      match hg.2 _ h1 with
      | ⟨c, hc⟩ =>
        have h3 : k = 2 * c := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ (2 * n + 1))
          rw [hc]; lib_nat
        refine ⟨pw (ring (4 * n + 3 + 1)) g c, ?_⟩
        rw [hk, h3, show 2 * c = c * 2 by lib_nat, ← TwoPower.pwpow]
        show _ = (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (ring (4 * n + 3 + 1)).one _) _
        lib_ring

def mtwo : Zp (4 * n + 3 + 1) := (ring (4 * n + 3 + 1)).add (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one

theorem mtwo_ne : mtwo n ≠ (ring (4 * n + 3 + 1)).zero := Eisen.two_ne_zero' (4 * n + 3) (by rw [show 4 * n + 3 = (4 * n + 1) + 2 by lib_nat]; exact Nat.le_add_left 2 _)

/-- the two square roots of c². -/
theorem two_roots (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (c : Zp (4 * n + 3 + 1)) (hc : c ≠ (ring (4 * n + 3 + 1)).zero) (x : Zp (4 * n + 3 + 1)) :
    delta (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).mul x x) ((ring (4 * n + 3 + 1)).mul c c) = (Cyclo4.cyc4 LibInt.intR).add (delta (Cyclo4.cyc4 LibInt.intR) x c) (delta (Cyclo4.cyc4 LibInt.intR) x ((ring (4 * n + 3 + 1)).neg c)) := by
  have d : c ≠ (ring (4 * n + 3 + 1)).neg c := fun e => hc (by
    have e2 : (ring (4 * n + 3 + 1)).mul (mtwo n) c = (ring (4 * n + 3 + 1)).zero := by
      calc (ring (4 * n + 3 + 1)).mul (mtwo n) c = (ring (4 * n + 3 + 1)).add c c := by unfold mtwo; lib_ring
        _ = (ring (4 * n + 3 + 1)).add c ((ring (4 * n + 3 + 1)).neg c) := congrArg ((ring (4 * n + 3 + 1)).add c) e
        _ = (ring (4 * n + 3 + 1)).zero := by lib_ring
    cases nozd (4 * n + 3) hpr _ _ e2 with
    | inl h => exact absurd h (mtwo_ne n)
    | inr h => exact h)
  unfold delta
  by_cases hx : (ring (4 * n + 3 + 1)).mul x x = (ring (4 * n + 3 + 1)).mul c c
  · rw [ite_pos' _ _ hx]
    have e : (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add x ((ring (4 * n + 3 + 1)).neg c)) ((ring (4 * n + 3 + 1)).add x c) = (ring (4 * n + 3 + 1)).zero := by
      rw [show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add x ((ring (4 * n + 3 + 1)).neg c)) ((ring (4 * n + 3 + 1)).add x c) = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).mul x x) ((ring (4 * n + 3 + 1)).neg ((ring (4 * n + 3 + 1)).mul c c)) by lib_ring, hx]; lib_ring
    cases nozd (4 * n + 3) hpr _ _ e with
    | inl h =>
      have ex : x = c := by calc x = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add x ((ring (4 * n + 3 + 1)).neg c)) c := by lib_ring
                                _ = c := by rw [h]; lib_ring
      rw [ite_pos' _ _ ex, ite_neg' _ _ (by rw [ex]; exact d)]; lib_ring
    | inr h =>
      have ex : x = (ring (4 * n + 3 + 1)).neg c := by calc x = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add x c) ((ring (4 * n + 3 + 1)).neg c) := by lib_ring
                                      _ = (ring (4 * n + 3 + 1)).neg c := by rw [h]; lib_ring
      rw [ite_neg' _ _ (by rw [ex]; exact fun e => d e.symm), ite_pos' _ _ ex]; lib_ring
  · rw [ite_neg' _ _ hx, ite_neg' _ _ (fun e => hx (by rw [e])), ite_neg' _ _ (fun e => hx (by rw [e]; lib_ring))]; lib_ring

theorem chi4_one_pw (ι x : Zp (4 * n + 3 + 1)) (h : chi4 n ι x = (1, 0)) : pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).one := by
  unfold chi4 at h
  by_cases h0 : x = (ring (4 * n + 3 + 1)).zero
  · rw [ite_pos' _ _ h0] at h; exact absurd (congrArg Prod.fst h) (fun e => Nat.noConfusion (Int.ofNat.inj e))
  · rw [ite_neg' _ _ h0] at h
    by_cases h1 : pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).one
    · exact h1
    · rw [ite_neg' _ _ h1] at h
      by_cases h2 : pw (ring (4 * n + 3 + 1)) x (n + 1) = ι
      · rw [ite_pos' _ _ h2] at h; exact absurd (congrArg Prod.fst h) (fun e => Nat.noConfusion (Int.ofNat.inj e))
      · rw [ite_neg' _ _ h2] at h
        by_cases h3 : pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one
        · rw [ite_pos' _ _ h3] at h; exact absurd (congrArg Prod.fst h) (fun e => Int.noConfusion e)
        · rw [ite_neg' _ _ h3] at h; exact absurd (congrArg Prod.fst h) (fun e => Nat.noConfusion (Int.ofNat.inj e))

theorem chi4_m1_pw (ι x : Zp (4 * n + 3 + 1)) (h : chi4 n ι x = (-1, 0)) : pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one := by
  unfold chi4 at h
  by_cases h0 : x = (ring (4 * n + 3 + 1)).zero
  · rw [ite_pos' _ _ h0] at h; exact absurd (congrArg Prod.fst h) (fun e => Int.noConfusion e)
  · rw [ite_neg' _ _ h0] at h
    by_cases h1 : pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).one
    · rw [ite_pos' _ _ h1] at h; exact absurd (congrArg Prod.fst h) (fun e => Int.noConfusion e)
    · rw [ite_neg' _ _ h1] at h
      by_cases h2 : pw (ring (4 * n + 3 + 1)) x (n + 1) = ι
      · rw [ite_pos' _ _ h2] at h; exact absurd (congrArg Prod.fst h) (fun e => Int.noConfusion e)
      · rw [ite_neg' _ _ h2] at h
        by_cases h3 : pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one
        · exact h3
        · rw [ite_neg' _ _ h3] at h; exact absurd (congrArg Prod.fst h) (fun e => Int.noConfusion e)

/-- ρ(a) = 1 ⇒ a^{(p−1)/2} = 1. -/
theorem rho_one_pw (_hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (_hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (a : Zp (4 * n + 3 + 1)) (h : rho n ι a = (1, 0)) : pw (ring (4 * n + 3 + 1)) a (2 * n + 2) = (ring (4 * n + 3 + 1)).one := by
  rw [show 2 * n + 2 = (n + 1) * 2 by lib_nat, ← TwoPower.pwpow]
  unfold rho at h
  rcases ResidueCriterion.chi4_cases n ι a with e | e | e | e | e
  · rw [e] at h; exact absurd (congrArg Prod.fst h) (fun e => Nat.noConfusion (Int.ofNat.inj e))
  · rw [chi4_one_pw n ι a e]; show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (ring (4 * n + 3 + 1)).one (ring (4 * n + 3 + 1)).one) (ring (4 * n + 3 + 1)).one = _; lib_ring
  · rw [e] at h; exact absurd (congrArg Prod.fst h) (fun e => Int.noConfusion e)
  · rw [chi4_m1_pw n ι a e]; show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (ring (4 * n + 3 + 1)).one ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = _; lib_ring
  · rw [e] at h; exact absurd (congrArg Prod.fst h) (fun e => Int.noConfusion e)

/-- **#{x : x² = a} = 1 + ρ(a).** -/
theorem sq_count (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (a : Zp (4 * n + 3 + 1)) :
    sumK (Cyclo4.cyc4 LibInt.intR) (fun x => delta (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).mul x x) a) (LL n) = (Cyclo4.cyc4 LibInt.intR).add (Cyclo4.cyc4 LibInt.intR).one (rho n ι a) := by
  by_cases ha : a = (ring (4 * n + 3 + 1)).zero
  · rw [ha, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun x => delta (Cyclo4.cyc4 LibInt.intR) x (ring (4 * n + 3 + 1)).zero) (fun x => by
      unfold delta
      by_cases hx : x = (ring (4 * n + 3 + 1)).zero
      · rw [ite_pos' _ _ hx, ite_pos' _ _ (by rw [hx]; lib_ring)]
      · rw [ite_neg' _ _ hx, ite_neg' _ _ (fun e => hx (by
          cases nozd (4 * n + 3) hpr _ _ e with
          | inl h => exact h
          | inr h => exact h))]), show sumK (Cyclo4.cyc4 LibInt.intR) (fun x => delta (Cyclo4.cyc4 LibInt.intR) x (ring (4 * n + 3 + 1)).zero) (LL n) = (Cyclo4.cyc4 LibInt.intR).one from CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR) (ring (4 * n + 3 + 1)).zero, rho_zero]; lib_ring
  · rcases QuartPrimary.rho_real n hpr ι hi a ha with e | e
    · match sq_root n hpr a ha (rho_one_pw n hpr ι hi a e) with
      | ⟨c, hc⟩ =>
        have hc0 : c ≠ (ring (4 * n + 3 + 1)).zero := fun e0 => ha (by rw [← hc, e0]; lib_ring)
        rw [← hc, sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun x => two_roots n hpr c hc0 x), sumK_add, show sumK (Cyclo4.cyc4 LibInt.intR) (fun x => delta (Cyclo4.cyc4 LibInt.intR) x c) (LL n) = (Cyclo4.cyc4 LibInt.intR).one from CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR) c,
          show sumK (Cyclo4.cyc4 LibInt.intR) (fun x => delta (Cyclo4.cyc4 LibInt.intR) x ((ring (4 * n + 3 + 1)).neg c)) (LL n) = (Cyclo4.cyc4 LibInt.intR).one from CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).neg c), hc, e]; rfl
    · have hz : ∀ x, delta (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).mul x x) a = (Cyclo4.cyc4 LibInt.intR).zero := fun x => by
        unfold delta
        rw [ite_neg' _ _ (fun ex => by
          have hx0 : x ≠ (ring (4 * n + 3 + 1)).zero := fun e0 => ha (by rw [← ex, e0]; lib_ring)
          have h1 := QuartPrimary.rho_sq n hpr ι hi x hx0
          rw [ex, e] at h1
          exact absurd (congrArg Prod.fst h1) (fun e' => Int.noConfusion e'))]
      rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ hz, HeckePrime.zsumR (Cyclo4.cyc4 LibInt.intR), e]; rfl

/-- J(ρ, χ) = Σ_t ρ(t) χ(1 − t). -/
def J2 (ι : Zp (4 * n + 3 + 1)) : Int × Int := sumK (Cyclo4.cyc4 LibInt.intR) (fun t => (Cyclo4.cyc4 LibInt.intR).mul (rho n ι t) (chi4 n ι (om n t))) (LL n)

def sh (t : Zp (4 * n + 3 + 1)) : Zp (4 * n + 3 + 1) := (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).add t t) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)
def shi (u : Zp (4 * n + 3 + 1)) : Zp (4 * n + 3 + 1) := (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add u (ring (4 * n + 3 + 1)).one) (h n)

theorem sh_shi (u : Zp (4 * n + 3 + 1)) : sh n (shi n u) = u := by
  unfold sh shi
  calc _ = (ring (4 * n + 3 + 1)).add ((ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).add u (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).add (h n) (h n))) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by lib_ring
    _ = u := by rw [hh]; lib_ring

theorem shi_sh (t : Zp (4 * n + 3 + 1)) : shi n (sh n t) = t := by
  unfold sh shi
  calc _ = (ring (4 * n + 3 + 1)).mul t ((ring (4 * n + 3 + 1)).add (h n) (h n)) := by lib_ring
    _ = t := by rw [hh]; lib_ring

theorem four_id (t : Zp (4 * n + 3 + 1)) : (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).mul (mtwo n) (mtwo n)) ((ring (4 * n + 3 + 1)).mul t (om n t)) = om n ((ring (4 * n + 3 + 1)).mul (sh n t) (sh n t)) := by
  unfold mtwo om sh; lib_ring

/-- **Duplication**: J(χ, χ) = χ(−1) J(ρ, χ). -/
theorem quart_dup (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) :
    Jq n (chi4 n ι) = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (J2 n ι) := by
  -- χ(4) J = Σ_s χ(1 − s²)
  have eA : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).mul (mtwo n) (mtwo n))) (Jq n (chi4 n ι)) = sumK (Cyclo4.cyc4 LibInt.intR) (fun s => chi4 n ι (om n ((ring (4 * n + 3 + 1)).mul s s))) (LL n) := by
    rw [show Jq n (chi4 n ι) = sumK (Cyclo4.cyc4 LibInt.intR) (f n ι) (LL n) from rfl, mul_sumK]
    rw [← FiniteRecChain.reindex (Cyclo4.cyc4 LibInt.intR) (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) (sh n) (shi n) (shi_sh n) (sh_shi n) (fun s => chi4 n ι (om n ((ring (4 * n + 3 + 1)).mul s s)))]
    exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun t => by rw [f_eq n hpr ι hi, ← chi4_mul n hpr ι hi, four_id]) _
  -- Σ_s χ(1 − s²) = Σ_v (1 + ρ(v)) χ(1 − v)
  have eB : sumK (Cyclo4.cyc4 LibInt.intR) (fun s => chi4 n ι (om n ((ring (4 * n + 3 + 1)).mul s s))) (LL n) = sumK (Cyclo4.cyc4 LibInt.intR) (fun v => (Cyclo4.cyc4 LibInt.intR).mul (sumK (Cyclo4.cyc4 LibInt.intR) (fun s => delta (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).mul s s) v) (LL n)) (chi4 n ι (om n v))) (LL n) := by
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun s => sumK (Cyclo4.cyc4 LibInt.intR) (fun v => (Cyclo4.cyc4 LibInt.intR).mul (delta (Cyclo4.cyc4 LibInt.intR) v ((ring (4 * n + 3 + 1)).mul s s)) (chi4 n ι (om n v))) (LL n))
      (fun s => (FiniteRecChain.pick (Cyclo4.cyc4 LibInt.intR) (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) (fun v => chi4 n ι (om n v)) _).symm), sumK_swap]
    exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun v => by
      rw [sumK_mul]; exact sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun s => by rw [delta_symm]) _) _
  have eC : sumK (Cyclo4.cyc4 LibInt.intR) (fun v => (Cyclo4.cyc4 LibInt.intR).mul (sumK (Cyclo4.cyc4 LibInt.intR) (fun s => delta (Cyclo4.cyc4 LibInt.intR) ((ring (4 * n + 3 + 1)).mul s s) v) (LL n)) (chi4 n ι (om n v))) (LL n) = J2 n ι := by
    rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun v => (Cyclo4.cyc4 LibInt.intR).add (chi4 n ι (om n v)) ((Cyclo4.cyc4 LibInt.intR).mul (rho n ι v) (chi4 n ι (om n v)))) (fun v => by rw [sq_count n hpr ι hi]; lib_ring), sumK_add]
    have e0 : sumK (Cyclo4.cyc4 LibInt.intR) (fun v => chi4 n ι (om n v)) (LL n) = (Cyclo4.cyc4 LibInt.intR).zero := by
      rw [FiniteRecChain.reindex (Cyclo4.cyc4 LibInt.intR) (LL n) (CMInert.complete_allZ (4 * n + 3 + 1) (Cyclo4.cyc4 LibInt.intR)) (om n) (om n) (om_om n) (om_om n) (chi4 n ι)]
      exact chi4_sum n hpr ι hi
    rw [e0]; unfold J2; lib_ring
  have e4 : chi4 n ι ((ring (4 * n + 3 + 1)).mul (mtwo n) (mtwo n)) = chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) := by
    rw [chi4_mul n hpr ι hi]; exact QuartPrimary.rho_two n hpr ι hi
  have hs : (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) = (Cyclo4.cyc4 LibInt.intR).one := by
    rw [← chi4_mul n hpr ι hi, show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (ring (4 * n + 3 + 1)).one by lib_ring]; exact chi_one n hpr ι hi
  rw [e4, eB, eC] at eA
  calc Jq n (chi4 n ι) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (Jq n (chi4 n ι)) := by rw [hs]; lib_ring
    _ = (Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) ((Cyclo4.cyc4 LibInt.intR).mul (chi4 n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) (Jq n (chi4 n ι))) := by lib_ring
    _ = _ := by rw [eA]

end QuartDup

#print axioms QuartDup.sq_root
#print axioms QuartDup.mtwo_ne
#print axioms QuartDup.two_roots
#print axioms QuartDup.chi4_one_pw
#print axioms QuartDup.chi4_m1_pw
#print axioms QuartDup.rho_one_pw
#print axioms QuartDup.sq_count
#print axioms QuartDup.sh_shi
#print axioms QuartDup.shi_sh
#print axioms QuartDup.four_id
#print axioms QuartDup.quart_dup
