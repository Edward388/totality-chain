/-
  lang/CycPkPow — the powers χ_cyc^w of the p-adic cyclotomic character (P1i-a): ρ_w(σ_a) = a^w mod p^(k+1) is a
  GalRepL ℚ p 1 on the same tower ℚ(ζ_(p^(k+1))), irreducible, matching t_ℓ = (1, ℓ^w) at every prime ℓ ≠ p.
  Everything follows from CycPkRep / CycPkMatch by x ≡ y (mod M) ⇒ x^w ≡ y^w and (xy)^w = x^w y^w.
    ipw_one, powCong            1^w = 1;  x − y = M t ⇒ x^w − y^w = M t'
    pw1, rhoW, rhoW_get         ρ_w(σ_a) = (a^w)
    invS, homW, invW, levW      the level representations
    compatW, rhoCycW            the GalRepL
    tCycW, frob_polyW, match_vW, match_cycW, gal_side_cycW   GalMatch with t_ℓ = (1, ℓ^w)
  Lean 4 core plus lang/CycPkMatch; proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.CycPkMatch

namespace CycPkPow

open NumField ZPDeg ZPRed2 GalFin GalRep LGLGal CycAut FTAChain CycPkRep

theorem ipw_one : ∀ w, ipw 1 w = 1
  | 0 => rfl
  | w + 1 => by
    show ipw 1 w * 1 = 1
    rw [ipw_one w]
    lib_int

/-- x ≡ y (mod M) ⇒ x^w ≡ y^w. -/
theorem powCong (x y M t : Int) (h : x - y = M * t) : ∀ w, Exists fun t' : Int => ipw x w - ipw y w = M * t'
  | 0 => ⟨0, by show (1 : Int) - 1 = M * 0; lib_int⟩
  | w + 1 => match powCong x y M t h w with
    | ⟨t', ht'⟩ => ⟨ipw x w * t + y * t', by
        show ipw x w * x - ipw y w * y = M * (ipw x w * t + y * t')
        rw [(by lib_int : ipw x w * x - ipw y w * y = ipw x w * (x - y) + y * (ipw x w - ipw y w)), h, ht']
        lib_int⟩

/-- the first row raised to the w-th power entrywise ([[x]] ↦ [[x^w]]). -/
def pw1 (w : Nat) : Mat → Mat
  | [] => []
  | r :: rs => r.map (fun x => ipw x w) :: rs

/-- ρ_w(σ_a) = (a^w). -/
def rhoW (j k : Nat) (hp : PrimeN (j + 1 + 1)) (w i : Nat) : Mat := pw1 w (rhoP j k hp i)

theorem rhoW_get (j k : Nat) (hp : PrimeN (j + 1 + 1)) (w i : Nat) (hi : i < (CycPkGal.galPk j k hp).G.length) :
    Exists fun e : Nat => FTAChain.rem (j + 1 + 1) e ≠ 0 ∧ ((CycPkGal.galPk j k hp).G.get ⟨i, hi⟩).s = mono e ∧
      ((CycPkGal.galPk j k hp).G.get ⟨i, hi⟩).d = 1 ∧ rhoW j k hp w i = [[ipw (Int.ofNat e) w]] :=
  match rho_get j k hp i hi with
  | ⟨e, hr, hs, hd, re⟩ => ⟨e, hr, hs, hd, by
      show pw1 w (rhoP j k hp i) = [[ipw (Int.ofNat e) w]]
      rw [re]
      rfl⟩

theorem homW (j k : Nat) (hp : PrimeN (j + 1 + 1)) (w : Nat) : ∀ a b c : Nat, ∀ ha : a < (CycPkGal.galPk j k hp).G.length,
    ∀ hb : b < (CycPkGal.galPk j k hp).G.length, ∀ hc : c < (CycPkGal.galPk j k hp).G.length,
    IsComp ((CycPkGal.galPk j k hp).G.get ⟨a, ha⟩) ((CycPkGal.galPk j k hp).G.get ⟨b, hb⟩)
      ((CycPkGal.galPk j k hp).G.get ⟨c, hc⟩) →
      MatEqMod (Int.ofNat ((j + 1 + 1) ^ (k + 1))) (rhoW j k hp w c) (mmI 1 (rhoW j k hp w a) (rhoW j k hp w b)) :=
  fun a b c ha hb hc h =>
  match rhoW_get j k hp w a ha, rhoW_get j k hp w b hb, rhoW_get j k hp w c hc with
  | ⟨ea, _, hsa, hda, ra⟩, ⟨eb, _, hsb, hdb, rb⟩, ⟨ec, _, hsc, hdc, rc⟩ =>
    match comp_idxP j k hp _ _ _ ea eb ec hsa hda hsb hdb hsc hdc h with
    | ⟨t, ht⟩ =>
      match powCong _ _ _ t ht w with
      | ⟨t', ht'⟩ => by
        rw [ra, rb, rc]
        rw [pow_mulI] at ht'
        exact mat1m _ _ _ _ t' ht'

/-- a has an inverse mod p^(k+1) when p ∤ a. -/
theorem invS (j k : Nat) (hp : PrimeN (j + 1 + 1)) (e : Nat) (hr : rem (j + 1 + 1) e ≠ 0) :
    Exists fun y : Int => Exists fun t : Int => Int.ofNat e * y - 1 = (Int.ofNat ((j + 1 + 1) ^ (k + 1))) * t :=
  match CycPkGal.invP j hp e hr with
  | ⟨b, t, hab⟩ => by
    have hab' : Int.ofNat e * Int.ofNat b = 1 + Int.ofNat (j + 1 + 1) * Int.ofNat t := congrArg Int.ofNat hab
    have g := geoI (Int.ofNat (j + 1 + 1) * -Int.ofNat t) k
    rw [pow_mulI, ofPowI] at g
    refine ⟨Int.ofNat b * gI (Int.ofNat (j + 1 + 1) * -Int.ofNat t) k, -(ipw (-Int.ofNat t) (k + 1)), ?_⟩
    rw [(by lib_int : Int.ofNat e * (Int.ofNat b * gI (Int.ofNat (j + 1 + 1) * -Int.ofNat t) k) - 1
        = Int.ofNat e * Int.ofNat b * gI (Int.ofNat (j + 1 + 1) * -Int.ofNat t) k - 1), hab',
      (by lib_int : (1 + Int.ofNat (j + 1 + 1) * Int.ofNat t) = (1 - Int.ofNat (j + 1 + 1) * -Int.ofNat t)), g]
    generalize Int.ofNat ((j + 1 + 1) ^ (k + 1)) = A
    generalize ipw (-Int.ofNat t) (k + 1) = B
    lib_int

theorem invW (j k : Nat) (hp : PrimeN (j + 1 + 1)) (w : Nat) : ∀ i, i < (CycPkGal.galPk j k hp).G.length →
    Exists fun B : Mat => SqDims 1 B ∧
      MatEqMod (Int.ofNat ((j + 1 + 1) ^ (k + 1))) (mmI 1 (rhoW j k hp w i) B) (idI 1) ∧ MatEqMod (Int.ofNat ((j + 1 + 1) ^ (k + 1))) (mmI 1 B (rhoW j k hp w i)) (idI 1) := fun i hi =>
  match rhoW_get j k hp w i hi with
  | ⟨e, hr, _, _, re⟩ =>
    match invS j k hp e hr with
    | ⟨y, t, ht⟩ =>
      match powCong _ _ _ t ht w with
      | ⟨t', ht'⟩ => by
        rw [pow_mulI, ipw_one] at ht'
        rw [re]
        exact ⟨[[ipw y w]], CycChi.dims1 _, mat1i _ _ _ _ ht',
          mat1i _ _ _ _ ((by lib_int : ipw y w * ipw (Int.ofNat e) w - 1 = ipw (Int.ofNat e) w * ipw y w - 1).trans ht')⟩

/-- the level k representation σ_a ↦ a^w mod p^(k+1). -/
def levW (j k : Nat) (hp : PrimeN (j + 1 + 1)) (w : Nat) : LevelRep NFQ.nfQ (j + 1 + 1) 1 (k + 1) where
  L := CycPk.nfCycPk j k hp
  ι := CycPkFrob.embQPk j k hp
  gal := CycPkGal.galPk j k hp
  rho := rhoW j k hp w
  dims := fun _ => CycChi.dims1 _
  inv := invW j k hp w
  hom := homW j k hp w

theorem compatW (j : Nat) (hp : PrimeN (j + 1 + 1)) (w : Nat) : ∀ k a b : Nat,
    ∀ ha : a < (levW j (k + 1) hp w).gal.G.length, ∀ hb : b < (levW j k hp w).gal.G.length,
    Restricts (embS j k hp) ((levW j (k + 1) hp w).gal.G.get ⟨a, ha⟩) ((levW j k hp w).gal.G.get ⟨b, hb⟩) →
      MatEqMod (Int.ofNat ((j + 1 + 1) ^ (k + 1))) ((levW j (k + 1) hp w).rho a) ((levW j k hp w).rho b) :=
  fun k a b ha hb h =>
  match rhoW_get j (k + 1) hp w a ha, rhoW_get j k hp w b hb with
  | ⟨ea, _, hsa, hda, ra⟩, ⟨eb, _, hsb, hdb, rb⟩ =>
    match restr_idxP j k hp _ _ ea eb hsa hda hsb hdb h with
    | ⟨t, ht⟩ =>
      match powCong _ _ _ t ht w with
      | ⟨t', ht'⟩ => by
        show MatEqMod _ (rhoW j (k + 1) hp w a) (rhoW j k hp w b)
        rw [ra, rb]
        exact matEq1 _ _ _ t' ht'

/-- **χ_cyc^w** as a GalRepL ℚ p 1. -/
def rhoCycW (j : Nat) (hp : PrimeN (j + 1 + 1)) (w : Nat) : GalRepL NFQ.nfQ (j + 1 + 1) 1 where
  lev := fun k => levW j k hp w
  j := fun k => embS j k hp
  over := fun _ => fun _ => rfl
  compat := compatW j hp w

/-- t_ℓ = (1, ℓ^w, 0, …). -/
def tCycW (w p : Nat) : Nat → Int
  | 0 => 1
  | 1 => ipw (Int.ofNat p) w
  | _ + 2 => 0

theorem frob_polyW (M : Int) (w : Nat) (v : Place NFQ.nfQ) (x q : Int) (h : ipw (Int.ofNat v.p) w - x = M * q) :
    PEqMod M (charPoly 1 [[x]]) (heckeChar 1 (normP v) (tCycW w v.p)) := fun i =>
  match i with
  | 0 => ⟨q, by
      show (1 : Int) * (-x * 1 + 0) - (-1 * 1 * ipw (Int.ofNat v.p) w) = M * q
      exact (by lib_int : (1 : Int) * (-x * 1 + 0) - (-1 * 1 * ipw (Int.ofNat v.p) w)
        = ipw (Int.ofNat v.p) w - x).trans h⟩
  | 1 => ⟨0, by
      show (1 : Int) * (1 * 1 + 0) - (1 * 1 * 1) = M * 0
      lib_int⟩
  | i + 2 => ⟨0, by
      show cf [] i - cf [] i = M * 0
      rw [cf_nil]
      lib_int⟩

/-- **Unram and HasFrobPoly at every ℓ ≠ p** for ρ_w. -/
theorem match_vW (j : Nat) (hp : PrimeN (j + 1 + 1)) (w : Nat) (v : Place NFQ.nfQ) (hne : v.p ∈ [(j + 1 + 1)] → False) :
    Unram (rhoCycW j hp w) v ∧ HasFrobPoly (rhoCycW j hp w) v (heckeChar 1 (normP v) (tCycW w v.p)) := by
  have hne' : v.p = (j + 1 + 1) → False := fun e => hne (by rw [e]; exact List.Mem.head _)
  refine ⟨(CycPkMatch.match_v j hp v hne).1, fun k Pa a ha hF => ?_⟩
  match CycPkMatch.dec j k v hne' with
  | ⟨e, q, he, hr, hvp⟩ =>
    match CycPkGal.invP j hp e hr with
    | ⟨b, t, hab⟩ =>
      have hN : normP v = e + ((j + 1 + 1) ^ k) * (j + 1 + 1) * q := (MatchI.normP_eq v).trans (hvp.trans (by lib_nat))
      have F0 := CycPkFrob.frob_pk j k hp v Pa e b t q hab hN
      match CycPkMatch.exp_bound j k hp a ha with
      | ⟨ea, hea, hs, hd, re⟩ =>
        have eq : ea = e := CycPkFrobU.frob_uniqP j k hp v Pa hne' _ (CycPkAut.sigPk j k hp e b t hab) ea e hs hd rfl rfl
          hea he hF F0
        have hc : Int.ofNat v.p - Int.ofNat e = Int.ofNat (((j + 1 + 1) ^ k) * (j + 1 + 1)) * Int.ofNat q := by
          rw [hvp, (show Int.ofNat (((j + 1 + 1) ^ k) * (j + 1 + 1) * q + e) = Int.ofNat (((j + 1 + 1) ^ k) * (j + 1 + 1)) * Int.ofNat q + Int.ofNat e from rfl)]
          lib_int
        match powCong _ _ _ _ hc w with
        | ⟨t', ht'⟩ =>
          show PEqMod (Int.ofNat (((j + 1 + 1) ^ k) * (j + 1 + 1))) (charPoly 1 (rhoW j k hp w a)) (heckeChar 1 (normP v) (tCycW w v.p))
          show PEqMod _ (charPoly 1 (pw1 w (rhoP j k hp a))) _
          rw [re, eq]
          exact frob_polyW _ w v _ t' ht'

theorem match_cycW (j : Nat) (hp : PrimeN (j + 1 + 1)) (w : Nat) :
    GalMatch (rhoCycW j hp w) (fun v i => tCycW w v.p i) :=
  ⟨[(j + 1 + 1)], fun v hne => match_vW j hp w v hne⟩

/-- **the Galois side of LGL for |·|^(−w)**: an irreducible p-adic ρ with det (X − ρ(Frob_ℓ)) = X − ℓ^w, ℓ ≠ p. -/
theorem gal_side_cycW (j : Nat) (hp : PrimeN (j + 1 + 1)) (w : Nat) :
    Exists fun ρ : GalRepL NFQ.nfQ (j + 1 + 1) 1 => GalIrr.Irreducible ρ ∧ GalMatch ρ (fun v i => tCycW w v.p i) :=
  ⟨rhoCycW j hp w, GL1Chi.irr_one _, match_cycW j hp w⟩

end CycPkPow

#print axioms CycPkPow.ipw_one
#print axioms CycPkPow.powCong
#print axioms CycPkPow.pw1
#print axioms CycPkPow.rhoW
#print axioms CycPkPow.rhoW_get
#print axioms CycPkPow.homW
#print axioms CycPkPow.invS
#print axioms CycPkPow.invW
#print axioms CycPkPow.levW
#print axioms CycPkPow.compatW
#print axioms CycPkPow.rhoCycW
#print axioms CycPkPow.tCycW
#print axioms CycPkPow.frob_polyW
#print axioms CycPkPow.match_vW
#print axioms CycPkPow.match_cycW
#print axioms CycPkPow.gal_side_cycW
