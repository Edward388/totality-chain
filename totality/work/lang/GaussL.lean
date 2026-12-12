/-
  lang/GaussL — Gauss's lemma over ℤ (tool F3 of NFDom). If f is monic with top index m + s and
      c f = q g    (c ≠ 0, g vanishing above m with g_m ≠ 0, q vanishing above s),
  then f = G H with G, H monic integer polynomials of degrees m and s. Strong induction on |c|: a prime P | c divides
  every coefficient of q g, hence (GaussP.prim_mul) all of q or all of g; divide it out. For c = 1 the top
  coefficients q_s g_m = 1 are units ±1 (GaussCoprime.int_unit). Consequently (no_factor) such an identity with
  m, s ≥ 1 contradicts IrrQ f.
    dva_split      P | every coefficient of q ⇒ q = P q'
    gaussN         the case c = N + 1 > 0, by induction on a bound for N
    gauss          any c ≠ 0
    no_factor      IrrQ f excludes c f = q g with 1 ≤ deg g, deg q
  Lean 4 core plus lang/GaussP, lang/CompY1, lang/GaussCoprime; proofs by hand, no axioms.
-/
import lang.GaussP
import lang.CompY1
import lang.GaussCoprime
import lang.ZPRing

namespace GaussL

open NumField ZPDeg ZPDeg2 ZPMod ZPRing FTAChain GaussP

theorem dva_split (P : Int) : ∀ q : ZP, DvA P q → Exists fun q' : ZP => ∀ k, cf q k = P * cf q' k
  | [], _ => ⟨[], fun k => by rw [cf_nil]; lib_int⟩
  | _ :: q, h =>
    match h 0, dva_split P q (fun k => h (k + 1)) with
    | ⟨t, ht⟩, ⟨q', hq'⟩ => ⟨t :: q', fun k => match k with
      | 0 => ht
      | k + 1 => hq' k⟩

theorem one_mul_ofNat (x : Int) : Int.ofNat (0 + 1) * x = x := by
  show (1 : Int) * x = x
  lib_int

theorem van_div (l : Nat) (q q' : ZP) (s : Nat) (hq' : ∀ k, cf q k = Int.ofNat (l + 1 + 1) * cf q' k)
    (hqv : VanAbove q s) : VanAbove q' s := fun i =>
  FermatUnique.cancelP l _ _ (((hq' _).symm.trans (hqv i)).trans (by lib_int : (0 : Int) = Int.ofNat (l + 1 + 1) * 0))

theorem bound (N u l K : Nat) (hu : N + 1 + 1 = (u + 1) * (l + 1 + 1)) (hN : N + 1 ≤ K + 1) : u ≤ K := by
  have h : u + ((u + 1) * l + u) + 1 + 1 = N + 1 + 1 :=
    (by lib_nat : u + ((u + 1) * l + u) + 1 + 1 = (u + 1) * (l + 1 + 1)).trans hu.symm
  exact Nat.le_trans (Nat.le.intro (Nat.succ.inj (Nat.succ.inj h))) (Nat.le_of_succ_le_succ hN)

/-- **Gauss's lemma for c = N + 1**. -/
theorem gaussN (f : ZP) (m s : Nat) (hfv : VanAbove f (m + s)) (hft : cf f (m + s) = 1) :
    ∀ K N : Nat, N ≤ K → ∀ q g : ZP, VanAbove g m → cf g m ≠ 0 → VanAbove q s →
      (∀ k, Int.ofNat (N + 1) * cf f k = cf (mulZ q g) k) →
      Exists fun G : ZP => Exists fun H : ZP =>
        VanAbove G m ∧ cf G m = 1 ∧ VanAbove H s ∧ cf H s = 1 ∧ PEq (mulZ G H) f
  | _, 0, _, q, g, hgv, _, hqv, he => by
    have ht := (top_mul g m hgv q s hqv).2
    have h1 : cf q s * cf g m = 1 :=
      ht.symm.trans ((he (m + s)).symm.trans ((congrArg (fun x => Int.ofNat (0 + 1) * x) hft).trans rfl))
    have hu : cf g m = 1 ∨ cf g m = -1 :=
      GaussCoprime.int_unit (cf g m) (cf q s) ((by lib_int : cf g m * cf q s = cf q s * cf g m).trans h1)
    have hee : cf g m * cf g m = 1 := match hu with
      | Or.inl h => by (rw [h]) <;> rfl
      | Or.inr h => by (rw [h]) <;> rfl
    refine ⟨scZ (cf g m) g, scZ (cf g m) q, fun i => ?_, ?_, fun i => ?_, ?_, fun k => ?_⟩
    · rw [cf_scZ, hgv i]; lib_int
    · rw [cf_scZ]; exact hee
    · rw [cf_scZ, hqv i]; lib_int
    · rw [cf_scZ, (by lib_int : cf g m * cf q s = cf q s * cf g m)]; exact h1
    · rw [mul_sc_left, mul_comm_cf, mul_sc_left, ← he k, one_mul_ofNat,
        (by lib_int : cf g m * (cf g m * cf f k) = (cf g m * cf g m) * cf f k), hee]
      lib_int
  | 0, N + 1, hN, _, _, _, _, _, _ => absurd hN (Nat.not_succ_le_zero N)
  | K + 1, N + 1, hN, q, g, hgv, hg0, hqv, he =>
    match FTAChain.lp_exists N with
    | ⟨l, ⟨0, hu⟩, _⟩ => absurd (hu.trans (nzero_mul _)) (fun e => Nat.noConfusion e)
    | ⟨l, ⟨u + 1, hu⟩, hmin⟩ =>
      have hp := FTAChain.lp_prime (N + 1 + 1) l ⟨u + 1, hu⟩ hmin
      have hc : Int.ofNat (N + 1 + 1) = Int.ofNat (l + 1 + 1) * Int.ofNat (u + 1) :=
        congrArg Int.ofNat (hu.trans (nmul_comm (u + 1) (l + 1 + 1)))
      have dvP : DvA (Int.ofNat (l + 1 + 1)) (mulZ q g) := fun k =>
        ⟨Int.ofNat (u + 1) * cf f k, by rw [← he k, hc]; lib_int⟩
      have hle := bound N u l K hu hN
      match prim_mul l hp q g dvP with
      | Or.inl hq =>
        match dva_split _ q hq with
        | ⟨q', hq'⟩ =>
          have hPq : PEq q (scZ (Int.ofNat (l + 1 + 1)) q') := fun i => (hq' i).trans (cf_scZ _ q' i).symm
          have he' : ∀ k, Int.ofNat (u + 1) * cf f k = cf (mulZ q' g) k := fun k =>
            FermatUnique.cancelP l _ _ (by
              rw [← mul_sc_left (Int.ofNat (l + 1 + 1)) g q' k, ← mul_congr_l g q _ hPq k, ← he k, hc]
              lib_int)
          gaussN f m s hfv hft K u hle q' g hgv hg0 (van_div l q q' s hq' hqv) he'
      | Or.inr hg =>
        match dva_split _ g hg with
        | ⟨g', hg'⟩ =>
          have hPg : PEq g (scZ (Int.ofNat (l + 1 + 1)) g') := fun i => (hg' i).trans (cf_scZ _ g' i).symm
          have hg'0 : cf g' m ≠ 0 := fun e => hg0 ((hg' m).trans (by rw [e]; lib_int))
          have hqg : ∀ k, cf (mulZ q g) k = Int.ofNat (l + 1 + 1) * cf (mulZ q g') k := fun k => by
            rw [mul_comm_cf q g k, mul_congr_l q g _ hPg k, mul_sc_left, mul_comm_cf g' q k]
          have he' : ∀ k, Int.ofNat (u + 1) * cf f k = cf (mulZ q g') k := fun k =>
            FermatUnique.cancelP l _ _ (by
              rw [← hqg k, ← he k, hc]
              lib_int)
          gaussN f m s hfv hft K u hle q g' (van_div l g g' m hg' hgv) hg'0 hqv he'

/-- **Gauss's lemma**: c f = q g with c ≠ 0 ⇒ f = G H, G and H monic integer of degrees m and s. -/
theorem gauss (f : ZP) (m s : Nat) (hfv : VanAbove f (m + s)) (hft : cf f (m + s) = 1) (c : Int) (hc : c ≠ 0)
    (q g : ZP) (hgv : VanAbove g m) (hg0 : cf g m ≠ 0) (hqv : VanAbove q s)
    (he : ∀ k, c * cf f k = cf (mulZ q g) k) :
    Exists fun G : ZP => Exists fun H : ZP =>
      VanAbove G m ∧ cf G m = 1 ∧ VanAbove H s ∧ cf H s = 1 ∧ PEq (mulZ G H) f :=
  match c, hc, he with
  | Int.ofNat 0, hc, _ => absurd rfl hc
  | Int.ofNat (N + 1), _, he => gaussN f m s hfv hft N N (Nat.le_refl N) q g hgv hg0 hqv he
  | Int.negSucc N, _, he =>
    gaussN f m s hfv hft N N (Nat.le_refl N) (scZ (-1) q) g hgv hg0
      (fun i => by rw [cf_scZ, hqv i]; lib_int)
      (fun k => by
        rw [mul_sc_left, ← he k]
        show Int.ofNat (N + 1) * cf f k = -1 * (-Int.ofNat (N + 1) * cf f k)
        lib_int)

/-- **no factorization**: IrrQ f excludes c f = q g with deg g = m + 1, deg q = s + 1. -/
theorem no_factor (f : ZP) (hirr : IrrQ f) (m s : Nat) (hfv : VanAbove f (m + 1 + (s + 1)))
    (hft : cf f (m + 1 + (s + 1)) = 1) (c : Int) (hc : c ≠ 0) (q g : ZP) (hgv : VanAbove g (m + 1))
    (hg0 : cf g (m + 1) ≠ 0) (hqv : VanAbove q (s + 1)) (he : ∀ k, c * cf f k = cf (mulZ q g) k) : False :=
  match gauss f (m + 1) (s + 1) hfv hft c hc q g hgv hg0 hqv he with
  | ⟨G, H, hGv, hGt, hHv, hHt, hGH⟩ =>
    match hirr G H (CompY1.monic_of_top G (m + 1) hGv hGt) (CompY1.monic_of_top H (s + 1) hHv hHt) hGH with
    | Or.inl h0 =>
      Nat.noConfusion ((deg_of_top G (m + 1) hGv (by rw [hGt]; exact fun e => zero_ne_one' e.symm)).symm.trans h0)
    | Or.inr h0 =>
      Nat.noConfusion ((deg_of_top H (s + 1) hHv (by rw [hHt]; exact fun e => zero_ne_one' e.symm)).symm.trans h0)

end GaussL

#print axioms GaussL.dva_split
#print axioms GaussL.one_mul_ofNat
#print axioms GaussL.van_div
#print axioms GaussL.bound
#print axioms GaussL.gaussN
#print axioms GaussL.gauss
#print axioms GaussL.no_factor
