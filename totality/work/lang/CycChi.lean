/-
  lang/CycChi — the quadratic character (a/p) of Gal(ℚ(ζ_p)/ℚ), p = 2h + 1 an odd prime, as an ℓ-adic Galois
  representation of ℚ (P1d'): at every level L_k = ℚ(ζ_p) with the group σ_1, …, σ_(p−1) (CycAll.galCyc),
  ρ(σ_a) = ((a/p)), and the transition maps are the identity embedding ℚ(ζ_p) → ℚ(ζ_p).
  σ_a ∘ σ_b = σ_c forces y^(ab) ≡ y^c in ℤ[y]/(Φ_p), so c = ab mod p (the powers w^0, …, w^(p−1) are distinct), and
  (ab/p) = (a/p)(b/p) (LegMul.legB_mul). Restriction along the identity forces a = b in the same way.
    bchi, chiQ, chi_sq            (a/p) ∈ {1, −1} from the Boolean Legendre symbol; χ² = 1
    sqS_congr, legB_rem           the symbol depends on a mod p
    chi_mul                       χ(ab mod p) = χ(a) χ(b)
    cst_zero_mul, hcomp_mono      Σ-composition with y^b: s^b
    pow_eq_idx                    w^a = w^b, a, b < p ⇒ a = b
    comp_idx, restr_idx           IsComp σ_a σ_b σ_c ⇒ c = ab mod p; Restricts id σ_a σ_b ⇒ a = b
    mat1, mat1', dims1            1 × 1 matrices
    rhoC, levC, embCC, rhoChiP    the level representations and the GalRepL ℚ ℓ 1
  Lean 4 core plus lang/CycAll, lang/LegMul, lang/RhoI; proofs by hand, no axioms.
-/
import lang.CycAll
import lang.LegMul
import lang.RhoI

namespace CycChi

open NumField ZPDeg ZPDeg2 ZPRed GalFin GalRep ZPRing PDiv CycAut QuotRing NFQuot CycAll

/-- 1 for true, −1 for false. -/
def bchi : Bool → Int
  | true => 1
  | false => -1

/-- the Legendre symbol (a/p) as an integer. -/
def chiQ (p a : Nat) : Int := bchi (QRChain.legB p a)

theorem chi_sq (p a : Nat) : chiQ p a * chiQ p a = 1 := by
  show bchi (QRChain.legB p a) * bchi (QRChain.legB p a) = 1
  cases QRChain.legB p a <;> rfl

theorem sqS_congr (m a a' : Nat) (h : FTAChain.rem m a = FTAChain.rem m a') :
    ∀ n, QRChain.sqS m a n = QRChain.sqS m a' n
  | 0 => by
    show Nat.beq (FTAChain.rem m (0 * 0)) (FTAChain.rem m a) = Nat.beq (FTAChain.rem m (0 * 0)) (FTAChain.rem m a')
    rw [h]
  | n + 1 => by
    show (QRChain.sqS m a n || Nat.beq (FTAChain.rem m ((n + 1) * (n + 1))) (FTAChain.rem m a))
      = (QRChain.sqS m a' n || Nat.beq (FTAChain.rem m ((n + 1) * (n + 1))) (FTAChain.rem m a'))
    rw [sqS_congr m a a' h n, h]

theorem legB_rem (m' x : Nat) : QRChain.legB (m' + 1) (FTAChain.rem (m' + 1) x) = QRChain.legB (m' + 1) x :=
  sqS_congr (m' + 1) _ _ (FTAChain.rem_idem m' x) (m' + 1)

/-- **(ab mod p / p) = (a/p)(b/p)** for 1 ≤ a, b < p, p = 2h + 1. -/
theorem chi_mul (j h : Nat) (hp : PrimeN (j + 1 + 1)) (hodd : j + 1 + 1 = h + h + 1) (a b : Nat)
    (ha1 : 1 ≤ a) (ha : a < j + 1 + 1) (hb1 : 1 ≤ b) (hb : b < j + 1 + 1) :
    chiQ (j + 1 + 1) (FTAChain.rem (j + 1 + 1) (a * b)) = chiQ (j + 1 + 1) a * chiQ (j + 1 + 1) b := by
  have hP : FTAChain.Pr (j + 1 + 1) := ⟨⟨j, rfl⟩, SplitI.hpr_of _ hp⟩
  have na := CycSig.not_dvd j a ha1 ha
  have nb := CycSig.not_dvd j b hb1 hb
  show bchi (QRChain.legB (j + 1 + 1) (FTAChain.rem (j + 1 + 1) (a * b)))
    = bchi (QRChain.legB (j + 1 + 1) a) * bchi (QRChain.legB (j + 1 + 1) b)
  rw [legB_rem (j + 1) (a * b)]
  rw [hodd] at hP na nb ⊢
  rw [LegMul.legB_mul h a b hP na nb]
  cases QRChain.legB (h + h + 1) a <;> cases QRChain.legB (h + h + 1) b <;> rfl

theorem cst_zero_mul (x : Int) : cst (0 * x) = polyR.zero := eqT _ _ fun k => by
  show cf (nz [0 * x]).1 k = cf polyR.zero.1 k
  rw [cf_nz]
  cases k with
  | zero => exact (by lib_int : (0 : Int) * x = 0).trans (cf0 0).symm
  | succ k' => exact (cf0 (k' + 1)).symm

/-- composing with y^b: the numerator of (s/1)^b. -/
theorem hcomp_mono (s : ZP) : ∀ b i, nz (hcompAux s (Int.ofNat 1) (CycAut.mono b) i)
    = polyR.mul (Frobenius.pw polyR (nz s) i) (Frobenius.pw polyR (nz s) b)
  | 0, i => by
    show nz (addZ (scZ (1 * Int.ofNat 1 ^ ([] : ZP).length) (powZ s i)) []) = _
    rw [nz_add, nz_sc1, nz_pow]
    show polyR.add (Frobenius.pw polyR (nz s) i) polyR.zero = polyR.mul (Frobenius.pw polyR (nz s) i) polyR.one
    lib_ring
  | b + 1, i => by
    show nz (addZ (scZ (0 * Int.ofNat 1 ^ (CycAut.mono b).length) (powZ s i))
        (hcompAux s (Int.ofNat 1) (CycAut.mono b) (i + 1))) = _
    rw [nz_add, nz_sc, cst_zero_mul, hcomp_mono s b (i + 1)]
    show polyR.add (polyR.mul polyR.zero (nz (powZ s i)))
        (polyR.mul (polyR.mul (Frobenius.pw polyR (nz s) i) (nz s)) (Frobenius.pw polyR (nz s) b))
      = polyR.mul (Frobenius.pw polyR (nz s) i) (polyR.mul (Frobenius.pw polyR (nz s) b) (nz s))
    lib_ring

/-- w^a = w^b with a, b < p ⇒ a = b. -/
theorem pow_eq_idx (j : Nat) (hp : PrimeN (j + 1 + 1)) (a b : Nat) (ha : a ≤ j + 1) (hb : b ≤ j + 1)
    (e : Frobenius.pw (RR j) (cl j Y) a = Frobenius.pw (RR j) (cl j Y) b) : a = b :=
  match Nat.lt_or_ge a b with
  | Or.inl hab => absurd (congrArg ((RR j).mul (RR j).one) e.symm)
      (CycRoots.dist_ne (RR j) (nozdC j hp) (one_ne j) (cl j Y) (j + 1) (hw j) (ho j hp) (RR j).one (one_ne j)
        a b hab hb)
  | Or.inr hge => match Nat.lt_or_ge b a with
    | Or.inl hba => absurd (congrArg ((RR j).mul (RR j).one) e)
        (CycRoots.dist_ne (RR j) (nozdC j hp) (one_ne j) (cl j Y) (j + 1) (hw j) (ho j hp) (RR j).one (one_ne j)
          b a hba ha)
    | Or.inr hge' => Nat.le_antisymm hge' hge

/-- w^x = w^(x mod p). -/
theorem pow_rem (j x : Nat) :
    Frobenius.pw (RR j) (cl j Y) x = Frobenius.pw (RR j) (cl j Y) (FTAChain.rem (j + 1 + 1) x) :=
  match FTAChain.rem_spec (j + 1) x with
  | ⟨q, r, _, hx, _, hr⟩ => by
    rw [hr, hx, (by lib_nat : q * (j + 1 + 1) + r = r + (j + 1 + 1) * q), CycRoots.pw_add, ← CycRoots.pw_pw, hw j,
      CycRoots.pw_one]
    lib_ring

theorem rem_le (j x : Nat) : FTAChain.rem (j + 1 + 1) x ≤ j + 1 :=
  Nat.le_of_lt_succ (QRChain.rem_lt' (j + 1) x)

/-- from ZeroIn Φ_p (u − v) in raw form to equal classes. -/
theorem cl_eq (j : Nat) (u v : ZP) (c1 c2 : Int) (h1 : c1 = 1) (h2 : c2 = 1)
    (h : ZeroIn (phi j) (addZ (scZ c1 u) (negZ (scZ c2 v)))) : cl j (nz u) = cl j (nz v) :=
  have hz : ZeroIn (phi j) (polyR.add (nz u) (polyR.neg (nz v))).1 :=
    zin_peq (phi j) (hm j) _ _ (fun i =>
      ((by rw [cf_addZ, cf_negZ, cf_scZ, cf_scZ, cf_nz, cf_nz, h1, h2]; lib_int :
          cf (addZ (scZ c1 u) (negZ (scZ c2 v))) i = cf (nz u).1 i + -cf (nz v).1 i)).trans
        ((cfA (nz u) (polyR.neg (nz v)) i).trans
          (congrArg (fun z => cf (nz u).1 i + z) (cfN (nz v) i))).symm) h
  have h0 : cl j (polyR.add (nz u) (polyR.neg (nz v))) = (RR j).zero := mk_of_zin (phi j) (hm j) _ hz
  CycRoots.eq_of_sub (RR j) _ _ ((congrArg ((RR j).add (cl j (nz u))) (mneg j (nz v))).symm.trans
    ((madd j _ _).symm.trans h0))

theorem clpw2 (j : Nat) (x : T) (a b : Nat) :
    cl j (Frobenius.pw polyR (Frobenius.pw polyR x a) b) = Frobenius.pw (RR j) (Frobenius.pw (RR j) (cl j x) a) b := by
  rw [mpw, mpw]

theorem one_pow_mul (k : Nat) : Int.ofNat (1 ^ k * 1) = 1 := by
  (rw [PlaceQ.one_pow]) <;> rfl

/-- **σ_a ∘ σ_b = σ_c ⇒ c = ab mod p**. -/
theorem comp_idx (j : Nat) (hp : PrimeN (j + 1 + 1)) (σ τ ρ : Aut (CycloIrr.nfCyc j hp)) (a b c : Nat)
    (hs : σ.s = CycAut.mono a) (hd : σ.d = 1) (ht : τ.s = CycAut.mono b) (htd : τ.d = 1)
    (hr : ρ.s = CycAut.mono c) (hrd : ρ.d = 1) (hc : c ≤ j + 1) (h : IsComp σ τ ρ) :
    c = FTAChain.rem (j + 1 + 1) (a * b) := by
  have h2 : ZeroIn (phi j) (addZ (scZ (Int.ofNat (σ.d ^ (τ.s.length - 1) * τ.d)) ρ.s)
      (negZ (scZ (Int.ofNat ρ.d) (hcomp τ.s σ.s (Int.ofNat σ.d))))) := h
  rw [hs, hd, ht, htd, hr, hrd] at h2
  have e := cl_eq j _ _ _ _ (one_pow_mul _) rfl h2
  have hh : nz (hcomp (CycAut.mono b) (CycAut.mono a) (Int.ofNat 1))
      = polyR.mul (Frobenius.pw polyR (nz (CycAut.mono a)) 0) (Frobenius.pw polyR (nz (CycAut.mono a)) b) :=
    hcomp_mono (CycAut.mono a) b 0
  have Rh : cl j (nz (hcomp (CycAut.mono b) (CycAut.mono a) (Int.ofNat 1)))
      = Frobenius.pw (RR j) (Frobenius.pw (RR j) (cl j Y) a) b := by
    rw [hh, nz_mono, mmul, clpw2, clpw2]
    show (RR j).mul (RR j).one (Frobenius.pw (RR j) (Frobenius.pw (RR j) (cl j Y) a) b) = _
    lib_ring
  have Lc : cl j (nz (CycAut.mono c)) = Frobenius.pw (RR j) (cl j Y) c := by
    rw [nz_mono, mpw]
  have e2 : Frobenius.pw (RR j) (cl j Y) c = Frobenius.pw (RR j) (cl j Y) (FTAChain.rem (j + 1 + 1) (a * b)) :=
    (Lc.symm.trans (e.trans Rh)).trans ((CycRoots.pw_pw (RR j) (cl j Y) a b).trans (pow_rem j (a * b)))
  exact pow_eq_idx j hp _ _ hc (rem_le j _) e2

/-- **restriction along the identity: Restricts id σ_a σ_b ⇒ a = b**. -/
theorem restr_idx (j : Nat) (hp : PrimeN (j + 1 + 1)) (ι : Emb (CycloIrr.nfCyc j hp) (CycloIrr.nfCyc j hp))
    (hie : ι.e = CycAut.mono 1) (hid : ι.d = 1) (σ τ : Aut (CycloIrr.nfCyc j hp)) (a b : Nat)
    (hs : σ.s = CycAut.mono a) (hd : σ.d = 1) (ht : τ.s = CycAut.mono b) (htd : τ.d = 1)
    (ha : a ≤ j + 1) (hb : b ≤ j + 1) (h : Restricts ι σ τ) : a = b := by
  have h2 : ZeroIn (phi j) (addZ (scZ ((Int.ofNat ι.d) ^ (τ.s.length - 1) * Int.ofNat τ.d) (hcomp ι.e σ.s (Int.ofNat σ.d)))
      (negZ (scZ ((Int.ofNat σ.d) ^ (ι.e.length - 1) * Int.ofNat ι.d) (hcomp τ.s ι.e (Int.ofNat ι.d))))) := h
  rw [hie, hid, hs, hd, ht, htd] at h2
  have e := cl_eq j _ _ _ _ (by (rw [ipow1]) <;> rfl) (by (rw [ipow1]) <;> rfl) h2
  have h1 : nz (hcomp (CycAut.mono 1) (CycAut.mono a) (Int.ofNat 1))
      = polyR.mul (Frobenius.pw polyR (nz (CycAut.mono a)) 0) (Frobenius.pw polyR (nz (CycAut.mono a)) 1) :=
    hcomp_mono (CycAut.mono a) 1 0
  have h3 : nz (hcomp (CycAut.mono b) (CycAut.mono 1) (Int.ofNat 1))
      = polyR.mul (Frobenius.pw polyR (nz (CycAut.mono 1)) 0) (Frobenius.pw polyR (nz (CycAut.mono 1)) b) :=
    hcomp_mono (CycAut.mono 1) b 0
  have L : cl j (nz (hcomp (CycAut.mono 1) (CycAut.mono a) (Int.ofNat 1))) = Frobenius.pw (RR j) (cl j Y) a := by
    rw [h1, nz_mono, mmul, clpw2, clpw2]
    show (RR j).mul (RR j).one ((RR j).mul (RR j).one (Frobenius.pw (RR j) (cl j Y) a)) = _
    lib_ring
  have Rt : cl j (nz (hcomp (CycAut.mono b) (CycAut.mono 1) (Int.ofNat 1))) = Frobenius.pw (RR j) (cl j Y) b := by
    rw [h3, nz_mono, mmul, clpw2, clpw2]
    show (RR j).mul (RR j).one (Frobenius.pw (RR j) ((RR j).mul (RR j).one (cl j Y)) b) = _
    rw [(show (RR j).mul (RR j).one (cl j Y) = cl j Y by lib_ring)]
    lib_ring
  exact pow_eq_idx j hp a b ha hb (L.symm.trans (e.trans Rt))

/-- [[x]] ≡ [[y]]·[[z]] when x = y z. -/
theorem mat1 (m x y z : Int) (h : x = y * z) : MatEqMod m [[x]] (mmI 1 [[y]] [[z]]) :=
  ⟨rfl, fun i k => ⟨0, match i, k with
    | 0, 0 => by
      show x - (y * z + 0) = m * 0
      rw [h]
      lib_int
    | 0, _ + 1 => by
      show (0 : Int) - 0 = m * 0
      lib_int
    | _ + 1, _ => by
      show (0 : Int) - 0 = m * 0
      lib_int⟩⟩

/-- [[y]]·[[z]] ≡ [[1]] = I when y z = 1. -/
theorem mat1' (m y z : Int) (h : y * z = 1) : MatEqMod m (mmI 1 [[y]] [[z]]) (idI 1) :=
  ⟨rfl, fun i k => ⟨0, match i, k with
    | 0, 0 => by
      show y * z + 0 - 1 = m * 0
      rw [h]
      lib_int
    | 0, _ + 1 => by
      show (0 : Int) - 0 = m * 0
      lib_int
    | _ + 1, _ => by
      show (0 : Int) - 0 = m * 0
      lib_int⟩⟩

theorem dims1 (x : Int) : SqDims 1 [[x]] := ⟨rfl, fun _ h => RhoI.mem1 h⟩

/-- ρ(σ_(i+1)) = ((i+1 / p)). -/
def rhoC (j : Nat) (i : Nat) : Mat := [[chiQ (j + 1 + 1) (1 + i)]]

theorem homC (j h : Nat) (hp : PrimeN (j + 1 + 1)) (hodd : j + 1 + 1 = h + h + 1) (m : Int) :
    ∀ a b c : Nat, ∀ ha : a < (galCyc j hp).G.length, ∀ hb : b < (galCyc j hp).G.length,
    ∀ hc : c < (galCyc j hp).G.length,
    IsComp ((galCyc j hp).G.get ⟨a, ha⟩) ((galCyc j hp).G.get ⟨b, hb⟩) ((galCyc j hp).G.get ⟨c, hc⟩) →
      MatEqMod m (rhoC j c) (mmI 1 (rhoC j a) (rhoC j b)) := fun a b c ha hb hc hcomp => by
  have ga := get_G j hp a ha
  have gb := get_G j hp b hb
  have gc := get_G j hp c hc
  have la : a < j + 1 := Nat.lt_of_lt_of_le ha (Nat.le_of_eq (len_G j hp))
  have lb : b < j + 1 := Nat.lt_of_lt_of_le hb (Nat.le_of_eq (len_G j hp))
  have lc : c < j + 1 := Nat.lt_of_lt_of_le hc (Nat.le_of_eq (len_G j hp))
  have ec := comp_idx j hp _ _ _ (1 + a) (1 + b) (1 + c) ga.1 ga.2 gb.1 gb.2 gc.1 gc.2
    (Nat.le_trans (Nat.le_of_eq (by lib_nat : 1 + c = c + 1)) lc) hcomp
  apply mat1
  show chiQ (j + 1 + 1) (1 + c) = chiQ (j + 1 + 1) (1 + a) * chiQ (j + 1 + 1) (1 + b)
  rw [ec]
  exact chi_mul j h hp hodd (1 + a) (1 + b) (Nat.le_add_right 1 a)
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (by lib_nat : 1 + a = a + 1)) (Nat.succ_lt_succ la))
    (Nat.le_add_right 1 b)
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (by lib_nat : 1 + b = b + 1)) (Nat.succ_lt_succ lb))

/-- **the level representation** Gal(ℚ(ζ_p)/ℚ) → GL_1(ℤ/ℓ^k). -/
def levC (j h : Nat) (hp : PrimeN (j + 1 + 1)) (hodd : j + 1 + 1 = h + h + 1) (ℓ k : Nat) :
    LevelRep NFQ.nfQ ℓ 1 k where
  L := CycloIrr.nfCyc j hp
  ι := embQC j hp
  gal := galCyc j hp
  rho := rhoC j
  dims := fun _ => dims1 _
  inv := fun i _ => ⟨rhoC j i, dims1 _, mat1' _ _ _ (chi_sq _ _), mat1' _ _ _ (chi_sq _ _)⟩
  hom := homC j h hp hodd _

/-- the identity embedding ℚ(ζ_p) → ℚ(ζ_p). -/
def embCC (j : Nat) (hp : PrimeN (j + 1 + 1)) : Emb (CycloIrr.nfCyc j hp) (CycloIrr.nfCyc j hp) :=
  ⟨CycAut.mono 1, 1, Nat.le_refl 1,
    zin_peq (phi j) (hm j) _ _ (fun i => cf_nz _ i)
      (zin_of_mk (phi j) (hm j) (nz (hcomp (phi j) (CycAut.mono 1) (Int.ofNat 1))) (by
        have hcr : nz (hcomp (phi j) (CycAut.mono 1) (Int.ofNat 1))
            = polyR.mul (Frobenius.pw polyR Y 0) (gs polyR Y (j + 1 + 1)) := hcomp_rep (CycAut.mono 1) (j + 1 + 1) 0
        show cl j (nz (hcomp (phi j) (CycAut.mono 1) (Int.ofNat 1))) = (RR j).zero
        rw [hcr, mmul, mgs, gsF]
        lib_ring))⟩

theorem compatC (j : Nat) (hp : PrimeN (j + 1 + 1)) (m : Int) : ∀ a b : Nat,
    ∀ ha : a < (galCyc j hp).G.length, ∀ hb : b < (galCyc j hp).G.length,
    Restricts (embCC j hp) ((galCyc j hp).G.get ⟨a, ha⟩) ((galCyc j hp).G.get ⟨b, hb⟩) →
      MatEqMod m (rhoC j a) (rhoC j b) := fun a b ha hb hr => by
  have ga := get_G j hp a ha
  have gb := get_G j hp b hb
  have la : a < j + 1 := Nat.lt_of_lt_of_le ha (Nat.le_of_eq (len_G j hp))
  have lb : b < j + 1 := Nat.lt_of_lt_of_le hb (Nat.le_of_eq (len_G j hp))
  have e := restr_idx j hp (embCC j hp) rfl rfl _ _ (1 + a) (1 + b) ga.1 ga.2 gb.1 gb.2
    (Nat.le_trans (Nat.le_of_eq (by lib_nat : 1 + a = a + 1)) la)
    (Nat.le_trans (Nat.le_of_eq (by lib_nat : 1 + b = b + 1)) lb) hr
  show MatEqMod m [[chiQ (j + 1 + 1) (1 + a)]] [[chiQ (j + 1 + 1) (1 + b)]]
  rw [e]
  exact RhoI.mat_refl _ _

/-- **the quadratic character (·/p) as an ℓ-adic Galois representation of ℚ**, p = 2h + 1. -/
def rhoChiP (j h : Nat) (hp : PrimeN (j + 1 + 1)) (hodd : j + 1 + 1 = h + h + 1) (ℓ : Nat) : GalRepL NFQ.nfQ ℓ 1 where
  lev := fun k => levC j h hp hodd ℓ (k + 1)
  j := fun _ => embCC j hp
  over := fun _ => fun _ => rfl
  compat := fun _ a b ha hb hr => compatC j hp _ a b ha hb hr

end CycChi

#print axioms CycChi.bchi
#print axioms CycChi.chiQ
#print axioms CycChi.chi_sq
#print axioms CycChi.sqS_congr
#print axioms CycChi.legB_rem
#print axioms CycChi.chi_mul
#print axioms CycChi.cst_zero_mul
#print axioms CycChi.hcomp_mono
#print axioms CycChi.pow_eq_idx
#print axioms CycChi.pow_rem
#print axioms CycChi.rem_le
#print axioms CycChi.cl_eq
#print axioms CycChi.clpw2
#print axioms CycChi.one_pow_mul
#print axioms CycChi.comp_idx
#print axioms CycChi.restr_idx
#print axioms CycChi.mat1
#print axioms CycChi.mat1'
#print axioms CycChi.dims1
#print axioms CycChi.rhoC
#print axioms CycChi.homC
#print axioms CycChi.levC
#print axioms CycChi.embCC
#print axioms CycChi.compatC
#print axioms CycChi.rhoChiP
