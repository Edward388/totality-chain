/-
  lang/CycPkMatch — the p-adic cyclotomic character matches t_ℓ = (1, ℓ) at every prime ℓ ≠ p (P1j J5d): GalMatch
  (rhoCyc) with S = {p}, so ℚ has, for every prime p, an irreducible p-adic Galois representation of dimension 1
  with det (X − ρ(Frob_ℓ)) = X − ℓ. At level k write ℓ = (p^(k+1)) q + e (p ∤ e); a prime 𝔓 | ℓ exists (CycPkSqf),
  σ_e is a Frobenius element at 𝔓 (CycPkFrob) and lies in the group list (CycPkGal), any Frobenius element of the
  list is σ_e (CycPkFrobU), and ρ(σ_e) = (e) ≡ ℓ mod p^(k+1).
    tCyc, frob_polyM              t_ℓ = (1, ℓ, 0, …); det (X − (x)) ≡ X − ℓ when ℓ ≡ x
    mem_idx, mono_inj, exp_bound  list positions; exponents of the group elements are < p^(k+1)
    dec                           ℓ = p^(k+1) q + e with p ∤ e
    match_v, match_cyc            Unram and HasFrobPoly at every ℓ ≠ p; GalMatch
    gal_side_cyc                  ∃ ρ : GalRepL ℚ p 1, irreducible, matching (1, ℓ) away from p
  Lean 4 core plus lang/CycPkRep, lang/CycPkFrobU, lang/CycPkSqf, lang/MatchC, lang/GL1Chi; proofs by hand, no axioms.
-/
import lang.CycPkRep
import lang.CycPkFrobU
import lang.CycPkSqf
import lang.MatchC
import lang.GL1Chi

namespace CycPkMatch

open NumField ZPDeg GalFin GalRep LGLGal CycAut FTAChain

/-- t_ℓ = (1, ℓ, 0, …). -/
def tCyc (p : Nat) : Nat → Int
  | 0 => 1
  | 1 => Int.ofNat p
  | _ + 2 => 0

/-- det (X − (x)) ≡ X − ℓ mod M when ℓ − x = M q. -/
theorem frob_polyM (M : Int) (v : Place NFQ.nfQ) (x q : Int) (h : Int.ofNat v.p - x = M * q) :
    PEqMod M (charPoly 1 [[x]]) (heckeChar 1 (normP v) (tCyc v.p)) := fun i =>
  match i with
  | 0 => ⟨q, by
      show (1 : Int) * (-x * 1 + 0) - (-1 * 1 * Int.ofNat v.p) = M * q
      exact (by lib_int : (1 : Int) * (-x * 1 + 0) - (-1 * 1 * Int.ofNat v.p) = Int.ofNat v.p - x).trans h⟩
  | 1 => ⟨0, by
      show (1 : Int) * (1 * 1 + 0) - (1 * 1 * 1) = M * 0
      lib_int⟩
  | i + 2 => ⟨0, by
      show cf [] i - cf [] i = M * 0
      rw [cf_nil]
      lib_int⟩

theorem mem_idx {α : Type} : ∀ (l : List α) (x : α), x ∈ l →
    Exists fun a : Nat => Exists fun ha : a < l.length => l.get ⟨a, ha⟩ = x
  | [], _, h => nomatch h
  | _ :: l, x, h => by
    cases h with
    | head => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    | tail _ h' =>
      match mem_idx l x h' with
      | ⟨a, ha, e⟩ => exact ⟨a + 1, Nat.succ_lt_succ ha, e⟩

theorem mono_inj (a b : Nat) (h : mono a = mono b) : a = b :=
  Nat.succ.inj ((CycPkRep.len_mono a).symm.trans ((congrArg List.length h).trans (CycPkRep.len_mono b)))

theorem exp_bound (j k : Nat) (hp : PrimeN (j + 1 + 1)) (i : Nat) (hi : i < (CycPkGal.galPk j k hp).G.length) :
    Exists fun e : Nat => e < ((j + 1 + 1) ^ k) * (j + 1 + 1) ∧ ((CycPkGal.galPk j k hp).G.get ⟨i, hi⟩).s = mono e ∧
      ((CycPkGal.galPk j k hp).G.get ⟨i, hi⟩).d = 1 ∧ CycPkRep.rhoP j k hp i = [[Int.ofNat e]] :=
  match CycPkRep.rho_get j k hp i hi,
    CycPkGal.range_glP j k hp _ _ _ (CycPkGal.get_memL (CycPkGal.galPk j k hp).G i hi) with
  | ⟨e, _, hs, hd, re⟩, ⟨e', _, he', hs', _⟩ =>
    have ee : e = e' := mono_inj e e' (hs.symm.trans hs')
    ⟨e, by
      rw [ee]
      exact Nat.lt_of_lt_of_le he' (Nat.le_of_eq (by generalize ((j + 1 + 1) ^ k) = Q; lib_nat)), hs, hd, re⟩

/-- ℓ = p^(k+1) q + e with e < p^(k+1) and p ∤ e. -/
theorem dec (j k : Nat) (v : Place NFQ.nfQ) (hne : v.p = (j + 1 + 1) → False) :
    Exists fun e : Nat => Exists fun q : Nat => e < ((j + 1 + 1) ^ k) * (j + 1 + 1) ∧ rem (j + 1 + 1) e ≠ 0 ∧ v.p = ((j + 1 + 1) ^ k) * (j + 1 + 1) * q + e :=
  match CycPkGal.npS j k with
  | ⟨n, hn⟩ =>
    match rem_spec n v.p with
    | ⟨q, e, kk, hx, hr, _⟩ =>
      have hvp : v.p = ((j + 1 + 1) ^ k) * (j + 1 + 1) * q + e := hx.trans (by rw [hn]; lib_nat)
      have hr0 : rem (j + 1 + 1) e ≠ 0 := fun h0 =>
        match rem_spec (j + 1) e with
        | ⟨q', r, _, he, _, hre⟩ => by
          have r0 : r = 0 := hre.symm.trans h0
          rw [r0] at he
          have hv : (j + 1 + 1) * (((j + 1 + 1) ^ k) * q + q') = v.p := by
            rw [hvp, he]
            generalize ((j + 1 + 1) ^ k) = Q
            lib_nat
          match v.prime.2 (j + 1 + 1) (((j + 1 + 1) ^ k) * q + q') hv with
          | Or.inl e1 => exact Nat.noConfusion (Nat.succ.inj e1)
          | Or.inr e1 =>
            rw [e1] at hv
            exact hne (hv.symm.trans (by lib_nat))
      have hlt : e < ((j + 1 + 1) ^ k) * (j + 1 + 1) := by
        rw [hn]
        exact Nat.le.intro ((by lib_nat : e + 1 + kk = e + (kk + 1)).trans hr)
      ⟨e, q, hlt, hr0, hvp⟩

/-- **Unram and HasFrobPoly at every ℓ ≠ p**. -/
theorem match_v (j : Nat) (hp : PrimeN (j + 1 + 1)) (v : Place NFQ.nfQ) (hne : v.p ∈ [(j + 1 + 1)] → False) :
    Unram (CycPkRep.rhoCyc j hp) v ∧ HasFrobPoly (CycPkRep.rhoCyc j hp) v (heckeChar 1 (normP v) (tCyc v.p)) := by
  have hne' : v.p = (j + 1 + 1) → False := fun e => hne (by rw [e]; exact List.Mem.head _)
  refine ⟨⟨fun k => ?_, fun k Pa => ?_⟩, fun k Pa a ha hF => ?_⟩
  · match CycPkSqf.place_pk j k hp v.p v.prime hne' with
    | ⟨P, hP⟩ => exact ⟨⟨P, hP, PlaceQ.over_any v P.g⟩, trivial⟩
  · match dec j k v hne' with
    | ⟨e, q, he, hr, hvp⟩ =>
      match CycPkGal.invP j hp e hr with
      | ⟨b, t, hab⟩ =>
        have hN : normP v = e + ((j + 1 + 1) ^ k) * (j + 1 + 1) * q := (MatchI.normP_eq v).trans (hvp.trans (by lib_nat))
        have F0 := CycPkFrob.frob_pk j k hp v Pa e b t q hab hN
        match CycPkGal.mem_glP j k hp ((j + 1 + 1) * ((j + 1 + 1) ^ k)) 0 e (Nat.zero_le e)
            (Nat.lt_of_lt_of_le he (Nat.le_of_eq (by generalize ((j + 1 + 1) ^ k) = Q; lib_nat))) hr with
        | ⟨τ, hm, hs, hd⟩ =>
          have Fτ : Frob Pa τ := MatchC.frob_congr Pa (CycPkAut.sigPk j k hp e b t hab) τ hs.symm hd.symm F0
          match mem_idx (CycPkGal.GP j k hp) τ hm with
          | ⟨a, ha, ga⟩ => exact ⟨a, ha, by
              show Frob Pa ((CycPkGal.GP j k hp).get ⟨a, ha⟩)
              rw [ga]
              exact Fτ⟩
  · match dec j k v hne' with
    | ⟨e, q, he, hr, hvp⟩ =>
      match CycPkGal.invP j hp e hr with
      | ⟨b, t, hab⟩ =>
        have hN : normP v = e + ((j + 1 + 1) ^ k) * (j + 1 + 1) * q := (MatchI.normP_eq v).trans (hvp.trans (by lib_nat))
        have F0 := CycPkFrob.frob_pk j k hp v Pa e b t q hab hN
        match exp_bound j k hp a ha with
        | ⟨ea, hea, hs, hd, re⟩ =>
          have eq : ea = e := CycPkFrobU.frob_uniqP j k hp v Pa hne' _ (CycPkAut.sigPk j k hp e b t hab) ea e hs hd rfl rfl hea he hF F0
          show PEqMod (Int.ofNat (((j + 1 + 1) ^ k) * (j + 1 + 1))) (charPoly 1 (CycPkRep.rhoP j k hp a)) (heckeChar 1 (normP v) (tCyc v.p))
          rw [re, eq]
          exact frob_polyM _ v _ (Int.ofNat q) (by
            rw [hvp, (show Int.ofNat (((j + 1 + 1) ^ k) * (j + 1 + 1) * q + e) = Int.ofNat (((j + 1 + 1) ^ k) * (j + 1 + 1)) * Int.ofNat q + Int.ofNat e from rfl)]
            lib_int)

/-- **the p-adic cyclotomic character matches (1, ℓ) away from p**. -/
theorem match_cyc (j : Nat) (hp : PrimeN (j + 1 + 1)) : GalMatch (CycPkRep.rhoCyc j hp) (fun v i => tCyc v.p i) :=
  ⟨[(j + 1 + 1)], fun v hne => match_v j hp v hne⟩

/-- **the Galois side of LGL for |·|^(−1)**: an irreducible p-adic ρ with det (X − ρ(Frob_ℓ)) = X − ℓ, ℓ ≠ p. -/
theorem gal_side_cyc (j : Nat) (hp : PrimeN (j + 1 + 1)) :
    Exists fun ρ : GalRepL NFQ.nfQ (j + 1 + 1) 1 => GalIrr.Irreducible ρ ∧ GalMatch ρ (fun v i => tCyc v.p i) :=
  ⟨CycPkRep.rhoCyc j hp, GL1Chi.irr_one _, match_cyc j hp⟩

end CycPkMatch

#print axioms CycPkMatch.tCyc
#print axioms CycPkMatch.frob_polyM
#print axioms CycPkMatch.mem_idx
#print axioms CycPkMatch.mono_inj
#print axioms CycPkMatch.exp_bound
#print axioms CycPkMatch.dec
#print axioms CycPkMatch.match_v
#print axioms CycPkMatch.match_cyc
#print axioms CycPkMatch.gal_side_cyc
