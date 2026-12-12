/-
  lang/CycPkFrobU — uniqueness of Frobenius in Gal(ℚ(ζ_(p^(k+1)))/ℚ) at a prime 𝔓 = (ℓ, H) over ℓ ≠ p (P1j tool J5d).
  The exponents m with y^m − 1 ∈ I = (ℓ, H) are closed under sums and differences (y is a unit mod I since
  y^n − 1 ∈ I, n = p^(k+1)), hence under gcd (Euclid, LibGcdF). If 1 ≤ m < n is such an exponent, g = gcd(m, n) is a
  proper divisor of p^(k+1), so g | p^k and y^N − 1 ∈ I (N = p^k); then p = Φ(y) − (y^N − 1) Σ ∈ I, so ℓ | p.
    q_mul, q_gcdF, q_gcd                     a predicate closed under + and − holds at gcd(a, b)
    iz_phiP, iz_n, iz_zero, q_add, iz_cancel, q_sub   I contains Φ and y^n − 1; y^e Z ∈ I ⇒ Z ∈ I
    not_oneP, not_N, not_lt                  p ∉ I; y^N − 1 ∉ I; y^m − 1 ∉ I for 1 ≤ m < n
    iz_frobP, frob_uniqP                     Frob 𝔓 σ_b ∧ Frob 𝔓 σ_c ⇒ b = c (b, c < n)
  Lean 4 core plus lang/CycPkFrob, lang/CycFrobU, lib/GcdFun; proofs by hand (lib_ring, lib_nat, lib_int), no axioms.
-/
import lang.CycPkGal
import lang.CycFrobU
import lib.GcdFun

namespace CycPkFrobU

open NumField ZPDeg ZPDeg2 ZPRed ZPRed2 GalFin ZPRing PDiv CycAut CycFrobU LibMod

section q
variable (Q : Nat → Prop) (h0 : Q 0) (hadd : ∀ a b, Q a → Q b → Q (a + b))
  (hsub : ∀ a b, Q (a + b) → Q b → Q a)

include h0 hadd in
theorem q_mul (a : Nat) (ha : Q a) : ∀ c, Q (a * c)
  | 0 => h0
  | c + 1 => hadd _ _ (q_mul a ha c) ha

include h0 hadd hsub in
theorem q_gcdF : ∀ f a b, b < f → Q a → Q b → Q (LibGcdF.gcdF f a b)
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, a, b, hb, ha, hbq => by
    show Q (cond (Nat.beq b 0) a (LibGcdF.gcdF f b (md b a)))
    cases h0' : Nat.beq b 0 with
    | true => exact ha
    | false =>
      have bpos := LibGcdF.beq_zero_false h0'
      have hrf : md b a < f := Nat.lt_of_lt_of_le (md_lt bpos a) (Nat.le_of_lt_succ hb)
      have e : md b a + b * dv b a = a := (by lib_nat : md b a + b * dv b a = b * dv b a + md b a).trans (spec b a).symm
      have hm : Q (md b a) := hsub (md b a) (b * dv b a) (by rw [e]; exact ha) (q_mul Q h0 hadd b hbq (dv b a))
      exact q_gcdF f b (md b a) hrf hbq hm

include h0 hadd hsub in
theorem q_gcd (a b : Nat) (ha : Q a) (hb : Q b) : Q (LibGcdF.gcd a b) :=
  q_gcdF Q h0 hadd hsub (a + b + 1) a b (Nat.succ_le_succ (LibMod.le_add_l b a)) ha hb
end q

theorem le_of_mul (m g c : Nat) (h : m = g * c) (hm : 1 ≤ m) : g ≤ m := by
  cases c with
  | zero =>
    rw [h] at hm
    exact absurd hm (Nat.not_succ_le_zero 0)
  | succ c =>
    rw [h, (by lib_nat : g * (c + 1) = g * c + g)]
    exact Nat.le_add_left _ _

section place
variable (j k : Nat) (hp : PrimeN (j + 1 + 1)) (v : Place NFQ.nfQ)
  (Pa : PrimeAbove NFQ.nfQ (CycPk.nfCycPk j k hp) (CycPkFrob.embQPk j k hp) v)

/-- Φ ∈ I. -/
theorem iz_phiP : Iz v.p Pa.P.g (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)) := by
  have h : DvdMod v.p Pa.P.g (CycPk.nfCycPk j k hp).f := by
    rw [← Pa.samep]
    exact Pa.P.dvd
  exact FrobUniq.zmp_of_dvd _ _ _ h

/-- y^(Np) − 1 ∈ I. -/
theorem iz_n : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y (((j + 1 + 1) ^ k) * (j + 1 + 1))) (polyR.neg polyR.one)) :=
  iz_eq _ _ _ _ (by rw [geo polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1), CycRoots.pw_pw])
    (iz_mul _ _ (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one)) _ (iz_phiP j k hp v Pa))

theorem iz_zero : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y 0) (polyR.neg polyR.one)) :=
  iz_eq _ _ _ _ (by show _ = polyR.add polyR.one (polyR.neg polyR.one); lib_ring)
    (iz_mul _ _ polyR.zero _ (iz_phiP j k hp v Pa))

theorem q_add (a b : Nat) (ha : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y a) (polyR.neg polyR.one)))
    (hb : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y b) (polyR.neg polyR.one))) :
    Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y (a + b)) (polyR.neg polyR.one)) :=
  iz_eq _ _ _ _ (by rw [CycRoots.pw_add polyR Y a b]; lib_ring)
    (iz_add _ _ _ _ (iz_mul _ _ (Frobenius.pw polyR Y a) _ hb) ha)

/-- **y^e Z ∈ I ⇒ Z ∈ I**. -/
theorem iz_cancel (e : Nat) (Z : T) (h : Iz v.p Pa.P.g (polyR.mul (Frobenius.pw polyR Y e) Z)) : Iz v.p Pa.P.g Z :=
  match CycPkGal.npS j k with
  | ⟨n, hn⟩ =>
    have hq : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y ((n + 1) * e)) (polyR.neg polyR.one)) :=
      q_mul (fun m => Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y m) (polyR.neg polyR.one)))
        (iz_zero j k hp v Pa) (q_add j k hp v Pa) (n + 1) (by
          show Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y (n + 1)) (polyR.neg polyR.one))
          rw [← hn]
          exact iz_n j k hp v Pa) e
    iz_eq _ _ _ _ (by
        rw [(by lib_nat : (n + 1) * e = n * e + e), CycRoots.pw_add polyR Y (n * e) e]
        lib_ring)
      (iz_add _ _ _ _ (iz_mul _ _ (Frobenius.pw polyR Y (n * e)) _ h)
        (iz_neg _ _ _ (iz_mul _ _ Z _ hq)))

theorem q_sub (a b : Nat) (hab : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y (a + b)) (polyR.neg polyR.one)))
    (hb : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y b) (polyR.neg polyR.one))) :
    Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y a) (polyR.neg polyR.one)) :=
  iz_cancel j k hp v Pa b _ (iz_eq _ _ _ _ (by rw [(by lib_nat : a + b = b + a), CycRoots.pw_add polyR Y b a]; lib_ring)
    (iz_add _ _ _ _ hab (iz_neg _ _ _ hb)))

variable (hne : v.p = (j + 1 + 1) → False)

include hne in
/-- p ∉ I. -/
theorem not_oneP (h : Iz v.p Pa.P.g (cst (Int.ofNat (j + 1 + 1)))) : False :=
  match h, ZPRed2.le_ex Pa.P.irr.2.1 with
  | ⟨W, hW⟩, ⟨n, hn⟩ =>
    match ConstMod.const_mod (Int.ofNat v.p) Pa.P.g Pa.P.irr.1 n hn (Int.ofNat (j + 1 + 1)) W (fun i =>
        match hW i with
        | ⟨t, ht⟩ => ⟨t, by
            rw [← cf_nz [Int.ofNat (j + 1 + 1)] i]
            exact ht⟩) with
    | ⟨t, ht⟩ => ndvd (j + 1 + 1) v.p hp v.prime.1 hne t ht

include hne in
/-- y^N − 1 ∉ I. -/
theorem not_N (h : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one))) : False :=
  not_oneP j k hp v Pa hne (iz_eq _ _ _ _ (by
      rw [gs_split polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1), CycAll.gs_one]
      lib_ring)
    (iz_add _ _ _ _ (iz_phiP j k hp v Pa)
      (iz_neg _ _ _ (iz_mul _ _ (ss polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)) _ h))))

include hne in
/-- **y^m − 1 ∉ I for 1 ≤ m < p^(k+1)**. -/
theorem not_lt (m : Nat) (hm1 : 1 ≤ m) (hm : m < ((j + 1 + 1) ^ k) * (j + 1 + 1))
    (h : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y m) (polyR.neg polyR.one))) : False := by
  have hg := q_gcd (fun m => Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y m) (polyR.neg polyR.one)))
    (iz_zero j k hp v Pa) (q_add j k hp v Pa) (q_sub j k hp v Pa) m (((j + 1 + 1) ^ k) * (j + 1 + 1)) h (iz_n j k hp v Pa)
  obtain ⟨c1, hc1⟩ := LibGcdF.gcd_dvd_left m (((j + 1 + 1) ^ k) * (j + 1 + 1))
  obtain ⟨c2, hc2⟩ := LibGcdF.gcd_dvd_right m (((j + 1 + 1) ^ k) * (j + 1 + 1))
  have hgm : LibGcdF.gcd m (((j + 1 + 1) ^ k) * (j + 1 + 1)) ≤ m := le_of_mul m _ c1 hc1 hm1
  match c2, hc2 with
  | 0, hc2 =>
    exact absurd (Nat.lt_of_lt_of_le hm (Nat.le_of_eq hc2)) (Nat.not_lt_zero m)
  | 1, hc2 =>
    exact Nat.lt_irrefl m (Nat.lt_of_lt_of_le hm (Nat.le_trans (Nat.le_of_eq (hc2.trans (by lib_nat))) hgm))
  | c + 2, hc2 =>
    obtain ⟨q, hq⟩ := PrimePowerOne.proper_div j k (LibGcdF.gcd m (((j + 1 + 1) ^ k) * (j + 1 + 1))) c (SplitI.hpr_of _ hp) hc2.symm
    have hN : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (polyR.neg polyR.one)) := by
      rw [hq, FTAChain.nmul_comm q (LibGcdF.gcd m (((j + 1 + 1) ^ k) * (j + 1 + 1)))]
      exact q_mul (fun m => Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y m) (polyR.neg polyR.one)))
        (iz_zero j k hp v Pa) (q_add j k hp v Pa) _ hg q
    exact not_N j k hp v Pa hne hN

/-- the Frobenius condition for σ with s = y^b, d = 1. -/
theorem iz_frobP (σ : Aut (CycPk.nfCycPk j k hp)) (b : Nat) (hs : σ.s = mono b) (hd : σ.d = 1) (hF : Frob Pa σ) :
    Iz v.p Pa.P.g (polyR.add (nz (mono b)) (polyR.neg (nz (powZ [0, 1] (normP v))))) := by
  have h2 : ZeroModP v.p Pa.P.g (addZ σ.s (negZ (scZ (Int.ofNat σ.d) (powZ [0, 1] (normP v))))) := hF.2
  rw [hs, hd] at h2
  have h3 : ZeroModP v.p Pa.P.g (addZ (mono b) (negZ (scZ 1 (powZ [0, 1] (normP v))))) := h2
  exact FrobUniq.zmp_lin v.p Pa.P.g 1 0 _ _ _ (fun i =>
    (cfA (nz (mono b)) (polyR.neg (nz (powZ [0, 1] (normP v)))) i).trans
      ((congrArg (fun z => cf (nz (mono b)).1 i + z) (cfN (nz (powZ [0, 1] (normP v))) i)).trans
        (by rw [cf_nz, cf_nz, cf_addZ, cf_negZ, cf_scZ]; lib_int))) h3 h3

include hne in
theorem not_diffP (b c : Nat) (hbc : b < c) (hc : c < ((j + 1 + 1) ^ k) * (j + 1 + 1))
    (h : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y c) (polyR.neg (Frobenius.pw polyR Y b)))) : False :=
  match Nat.le.dest hbc with
  | ⟨m, hm⟩ =>
    not_lt j k hp v Pa hne (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
      (Nat.lt_of_le_of_lt (Nat.le.intro ((by lib_nat : m + 1 + b = b + 1 + m).trans hm)) hc)
      (iz_cancel j k hp v Pa b _ (iz_eq _ _ _ _ (by
          rw [← hm, (by lib_nat : b + 1 + m = b + (m + 1)), CycRoots.pw_add polyR Y b (m + 1)]
          lib_ring) h))

include hne in
/-- **Frobenius is unique**: Frob 𝔓 σ_b ∧ Frob 𝔓 σ_c ⇒ b = c (b, c < p^(k+1), ℓ ≠ p). -/
theorem frob_uniqP (σ τ : Aut (CycPk.nfCycPk j k hp)) (b c : Nat) (hs : σ.s = mono b) (hd : σ.d = 1)
    (ht : τ.s = mono c) (htd : τ.d = 1) (hb : b < ((j + 1 + 1) ^ k) * (j + 1 + 1)) (hc : c < ((j + 1 + 1) ^ k) * (j + 1 + 1))
    (Fb : Frob Pa σ) (Fc : Frob Pa τ) : b = c :=
  have d : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y b) (polyR.neg (Frobenius.pw polyR Y c))) :=
    iz_eq _ _ _ _ (by rw [nz_mono, nz_mono]; lib_ring)
      (iz_add _ _ _ _ (iz_frobP j k hp v Pa σ b hs hd Fb) (iz_neg _ _ _ (iz_frobP j k hp v Pa τ c ht htd Fc)))
  match Nat.lt_or_ge b c with
  | Or.inl hbc => (not_diffP j k hp v Pa hne b c hbc hc (iz_eq _ _ _ _ (by lib_ring) (iz_neg _ _ _ d))).elim
  | Or.inr hge => match Nat.lt_or_ge c b with
    | Or.inl hcb => (not_diffP j k hp v Pa hne c b hcb hb d).elim
    | Or.inr hge' => Nat.le_antisymm hge' hge

end place

end CycPkFrobU

#print axioms CycPkFrobU.q_mul
#print axioms CycPkFrobU.q_gcdF
#print axioms CycPkFrobU.q_gcd
#print axioms CycPkFrobU.le_of_mul
#print axioms CycPkFrobU.iz_phiP
#print axioms CycPkFrobU.iz_n
#print axioms CycPkFrobU.iz_zero
#print axioms CycPkFrobU.q_add
#print axioms CycPkFrobU.iz_cancel
#print axioms CycPkFrobU.q_sub
#print axioms CycPkFrobU.not_oneP
#print axioms CycPkFrobU.not_N
#print axioms CycPkFrobU.not_lt
#print axioms CycPkFrobU.iz_frobP
#print axioms CycPkFrobU.not_diffP
#print axioms CycPkFrobU.frob_uniqP
