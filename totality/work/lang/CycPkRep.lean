/-
  lang/CycPkRep — the ℓ-adic cyclotomic character of ℚ as a GalRepL ℚ ℓ 1 (P1j tool J5c), ℓ = p = j + 2 prime.
  Level k: L_k = ℚ(ζ_(p^(k+1))) with Galois group {σ_a : p ∤ a} (CycPkGal), ρ(σ_a) = (a) mod p^(k+1). Composition
  σ_a σ_b = σ_c gives ζ^c = ζ^(ab), so c ≡ ab (the powers ζ^r, r < p^(k+1), are distinct); the inverse of a is
  b (1 + v + … + v^k) with ab = 1 − v, v = −pt; the transition L_k → L_(k+1) is ζ ↦ ζ^p (Φ_(p^(k+1))(y^p) = Φ_(p^(k+2))),
  and Restricts σ_a σ_b forces ζ^(pa) = ζ^(pb), so a ≡ b mod p^(k+1).
    ofAdd, ofMul, ipw, ofPowI, pow_mulI, gI, geoI   integer bookkeeping; (1 − v)(1 + … + v^k) = 1 − v^(k+1)
    pw_red, idx_mod                            w^x = w^y, w of exact order n ⇒ n | x − y
    mlt, distP, idxP                           the exponents of ζ modulo p^(k+1)
    cl_eqP, comp_idxP                          σ_a σ_b = σ_c ⇒ c ≡ ab
    nthO, nth_get, len_mono, exO, rhoP, range2, rho_get   ρ(σ) = (exponent of σ)
    mat1m, mat1i, matEq1, homP, invP', levP    the level representation
    hgs_one, embS, restr_idxP, compatP, rhoCyc the transition maps and the GalRepL
  Lean 4 core plus lang/CycPkGal, lang/CycChi; proofs by hand (lib_ring, lib_nat, lib_int), no axioms.
-/
import lang.CycPkGal
import lang.CycChi

namespace CycPkRep

open NumField ZPDeg ZPRed ZPRing PDiv CycAut GalFin GalRep FTAChain

theorem ofAdd (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

theorem ofMul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

/-- integer powers by recursion. -/
def ipw (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => ipw x n * x

theorem ofPowI (p : Nat) : ∀ n, ipw (Int.ofNat p) n = Int.ofNat (p ^ n)
  | 0 => rfl
  | n + 1 => by
    show ipw (Int.ofNat p) n * Int.ofNat p = Int.ofNat (p ^ n * p)
    rw [ofPowI p n]
    rfl

theorem pow_mulI (a b : Int) : ∀ n, ipw (a * b) n = ipw a n * ipw b n
  | 0 => show (1 : Int) = 1 * 1 by lib_int
  | n + 1 => by
    show ipw (a * b) n * (a * b) = ipw a n * a * (ipw b n * b)
    rw [pow_mulI a b n]
    generalize ipw a n = A
    generalize ipw b n = B
    lib_int

/-- 1 + v + … + v^n. -/
def gI (v : Int) : Nat → Int
  | 0 => 1
  | n + 1 => 1 + v * gI v n

theorem geoI (v : Int) : ∀ n, (1 - v) * gI v n = 1 - ipw v (n + 1)
  | 0 => show (1 - v) * 1 = 1 - 1 * v by lib_int
  | n + 1 => by
    show (1 - v) * (1 + v * gI v n) = 1 - ipw v (n + 1) * v
    rw [(by lib_int : (1 - v) * (1 + v * gI v n) = (1 - v) + v * ((1 - v) * gI v n)), geoI v n]
    generalize ipw v (n + 1) = A
    lib_int

section
variable {R : Type} (K : DetChain.CRing R)

theorem pw_red (w : R) (m : Nat) (hw : Frobenius.pw K w (m + 1) = K.one) (q r : Nat) :
    Frobenius.pw K w (q * (m + 1) + r) = Frobenius.pw K w r := by
  rw [CycRoots.pw_add, (by lib_nat : q * (m + 1) = (m + 1) * q), ← CycRoots.pw_pw, hw, CycRoots.pw_one]
  lib_ring

/-- **w^x = w^y with w of exact order m + 1 ⇒ (m + 1) | x − y**. -/
theorem idx_mod (w : R) (m : Nat) (hw : Frobenius.pw K w (m + 1) = K.one)
    (hd : ∀ r1 r2, r1 < m + 1 → r2 < m + 1 → Frobenius.pw K w r1 = Frobenius.pw K w r2 → r1 = r2)
    (x y : Nat) (h : Frobenius.pw K w x = Frobenius.pw K w y) :
    Exists fun t : Int => Int.ofNat x - Int.ofNat y = Int.ofNat (m + 1) * t :=
  match rem_spec m x, rem_spec m y with
  | ⟨q1, r1, k1, hx, hr1, _⟩, ⟨q2, r2, k2, hy, hr2, _⟩ =>
    have l1 : r1 < m + 1 := Nat.le.intro ((by lib_nat : r1 + 1 + k1 = r1 + (k1 + 1)).trans hr1)
    have l2 : r2 < m + 1 := Nat.le.intro ((by lib_nat : r2 + 1 + k2 = r2 + (k2 + 1)).trans hr2)
    have e : Frobenius.pw K w r1 = Frobenius.pw K w r2 := by
      rw [← pw_red K w m hw q1 r1, ← pw_red K w m hw q2 r2, ← hx, ← hy]
      exact h
    have er : r1 = r2 := hd r1 r2 l1 l2 e
    ⟨Int.ofNat q1 - Int.ofNat q2, by
      rw [hx, hy, ofAdd, ofAdd, ofMul, ofMul, er]
      lib_int⟩
end

theorem mlt (j a b : Nat) (h : a < b) : (j + 1 + 1) * a < (j + 1 + 1) * b :=
  match Nat.le.dest h with
  | ⟨t, ht⟩ => by
    rw [← ht, (by lib_nat : (j + 1 + 1) * (a + 1 + t) = (j + 1 + 1) * a + 1 + (j + 1 + (j + 1 + 1) * t))]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

theorem distP (j k : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ r1 r2, r1 < (j + 1 + 1) ^ k * (j + 1 + 1) →
    r2 < (j + 1 + 1) ^ k * (j + 1 + 1) → Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) r1 = Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) r2 → r1 = r2 :=
  fun r1 r2 h1 h2 e => match Nat.lt_or_ge r1 r2 with
  | Or.inl hlt => absurd e.symm (CycPkGal.ne_pow j k hp r1 r2 hlt h2)
  | Or.inr hge => match Nat.lt_or_ge r2 r1 with
    | Or.inl hlt => absurd e (CycPkGal.ne_pow j k hp r2 r1 hlt h1)
    | Or.inr hge' => Nat.le_antisymm hge' hge

/-- the exponents of ζ modulo p^(k+1). -/
theorem idxP (j k : Nat) (hp : PrimeN (j + 1 + 1)) (x y : Nat)
    (h : Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) x = Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) y) :
    Exists fun t : Int => Int.ofNat x - Int.ofNat y = Int.ofNat ((j + 1 + 1) ^ k * (j + 1 + 1)) * t :=
  match CycPkGal.npS j k with
  | ⟨n, hn⟩ => by
    have hw' : Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) (n + 1) = ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one := by rw [← hn]; exact CycPkFrob.hw j k
    rw [hn]
    exact idx_mod (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) n hw' (fun r1 r2 h1 h2 e => distP j k hp r1 r2 (by rw [hn]; exact h1) (by rw [hn]; exact h2) e)
      x y h

theorem cl_eqP (j k : Nat) (u v : ZP) (c1 c2 : Int) (h1 : c1 = 1) (h2 : c2 = 1)
    (h : ZeroIn (CycPkFrob.F j k) (addZ (scZ c1 u) (negZ (scZ c2 v)))) : NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (nz u) = NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (nz v) := by
  have hz : ZeroIn (CycPkFrob.F j k) (polyR.add (nz u) (polyR.neg (nz v))).1 :=
    NFQuot.zin_peq (CycPkFrob.F j k) (CycPkFrob.hmF j k) _ _ (fun i =>
      ((by rw [cf_addZ, cf_negZ, cf_scZ, cf_scZ, cf_nz, cf_nz, h1, h2]; lib_int :
          cf (addZ (scZ c1 u) (negZ (scZ c2 v))) i = cf (nz u).1 i + -cf (nz v).1 i)).trans
        ((cfA (nz u) (polyR.neg (nz v)) i).trans
          (congrArg (fun z => cf (nz u).1 i + z) (cfN (nz v) i))).symm) h
  have h0 : NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (polyR.add (nz u) (polyR.neg (nz v))) = ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).zero := NFQuot.mk_of_zin (CycPkFrob.F j k) (CycPkFrob.hmF j k) _ hz
  rw [NFCl.madd, NFCl.mneg] at h0
  exact CycRoots.eq_of_sub (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) _ _ h0

/-- **σ_a σ_b = σ_c ⇒ c ≡ ab mod p^(k+1)**. -/
theorem comp_idxP (j k : Nat) (hp : PrimeN (j + 1 + 1)) (σ τ ρ : Aut (CycPk.nfCycPk j k hp)) (a b c : Nat)
    (hs : σ.s = mono a) (hd : σ.d = 1) (ht : τ.s = mono b) (htd : τ.d = 1)
    (hr : ρ.s = mono c) (hrd : ρ.d = 1) (h : IsComp σ τ ρ) :
    Exists fun t : Int => Int.ofNat c - Int.ofNat a * Int.ofNat b = Int.ofNat ((j + 1 + 1) ^ k * (j + 1 + 1)) * t := by
  have h2 : ZeroIn (CycPkFrob.F j k) (addZ (scZ (Int.ofNat (σ.d ^ (τ.s.length - 1) * τ.d)) ρ.s)
      (negZ (scZ (Int.ofNat ρ.d) (hcomp τ.s σ.s (Int.ofNat σ.d))))) := h
  rw [hs, hd, ht, htd, hr, hrd] at h2
  have e := cl_eqP j k _ _ _ _ (CycChi.one_pow_mul _) rfl h2
  have hh : nz (hcomp (mono b) (mono a) (Int.ofNat 1))
      = polyR.mul (Frobenius.pw polyR (nz (mono a)) 0) (Frobenius.pw polyR (nz (mono a)) b) :=
    CycChi.hcomp_mono (mono a) b 0
  rw [hh, nz_mono, nz_mono, NFCl.mmul, NFCl.mpw (CycPkFrob.F j k) (CycPkFrob.hmF j k) (Frobenius.pw polyR Y a) b,
    NFCl.mpw (CycPkFrob.F j k) (CycPkFrob.hmF j k) (Frobenius.pw polyR Y a) 0, NFCl.mpw (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y a, NFCl.mpw (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y c] at e
  have e2 : Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) c = Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) (a * b) :=
    e.trans ((by lib_ring : ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).mul ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one (Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) a) b)
      = Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) a) b).trans (CycRoots.pw_pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) _ a b))
  exact idxP j k hp c (a * b) e2

/-- the i-th entry of a list. -/
def nthO {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: l, i + 1 => nthO l i

theorem nth_get {α : Type} : ∀ (l : List α) (i : Nat) (h : i < l.length), nthO l i = some (l.get ⟨i, h⟩)
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nth_get l i (Nat.lt_of_succ_lt_succ h)

theorem len_mono : ∀ e, (mono e).length = e + 1
  | 0 => rfl
  | e + 1 => congrArg Nat.succ (len_mono e)

/-- the exponent a of σ_a = (y ↦ y^a). -/
def exO {L : NF} : Option (Aut L) → Int
  | some σ => Int.ofNat (σ.s.length - 1)
  | none => 1

/-- ρ(σ_a) = (a). -/
def rhoP (j k : Nat) (hp : PrimeN (j + 1 + 1)) (i : Nat) : Mat := [[exO (nthO (CycPkGal.GP j k hp) i)]]

theorem range2 (j k : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ m a τ, τ ∈ CycPkGal.glP j k hp m a →
    Exists fun e : Nat => FTAChain.rem (j + 1 + 1) e ≠ 0 ∧ τ.s = mono e ∧ τ.d = 1
  | 0, _, _, hm => nomatch hm
  | m + 1, a, τ, hm => by
    match Nat.decEq (FTAChain.rem (j + 1 + 1) a) 0 with
    | isTrue h =>
      rw [CycPkGal.glP_skip j k hp m a h] at hm
      exact range2 j k hp m (a + 1) τ hm
    | isFalse h =>
      rw [CycPkGal.glP_keep j k hp m a h] at hm
      cases hm with
      | head => exact ⟨a, h, rfl, rfl⟩
      | tail _ hm' => exact range2 j k hp m (a + 1) τ hm'

theorem rho_get (j k : Nat) (hp : PrimeN (j + 1 + 1)) (i : Nat) (hi : i < (CycPkGal.galPk j k hp).G.length) :
    Exists fun e : Nat => FTAChain.rem (j + 1 + 1) e ≠ 0 ∧ ((CycPkGal.galPk j k hp).G.get ⟨i, hi⟩).s = mono e ∧
      ((CycPkGal.galPk j k hp).G.get ⟨i, hi⟩).d = 1 ∧ rhoP j k hp i = [[Int.ofNat e]] :=
  match range2 j k hp _ _ _ (CycPkGal.get_memL (CycPkGal.galPk j k hp).G i hi) with
  | ⟨e, hr, hs, hd⟩ => ⟨e, hr, hs, hd, by
      show [[exO (nthO (CycPkGal.GP j k hp) i)]] = [[Int.ofNat e]]
      rw [nth_get (CycPkGal.GP j k hp) i hi]
      show [[Int.ofNat (((CycPkGal.galPk j k hp).G.get ⟨i, hi⟩).s.length - 1)]] = [[Int.ofNat e]]
      rw [hs, len_mono]
      rfl⟩

/-- [[x]] ≡ [[y]]·[[z]] when x − yz = m t. -/
theorem mat1m (m x y z t : Int) (h : x - y * z = m * t) : MatEqMod m [[x]] (mmI 1 [[y]] [[z]]) :=
  ⟨rfl, fun i kk => match i, kk with
    | 0, 0 => ⟨t, (by lib_int : x - (y * z + 0) = x - y * z).trans h⟩
    | 0, _ + 1 => ⟨0, by show (0 : Int) - 0 = m * 0; lib_int⟩
    | _ + 1, _ => ⟨0, by show (0 : Int) - 0 = m * 0; lib_int⟩⟩

/-- [[x]]·[[y]] ≡ I when xy − 1 = m t. -/
theorem mat1i (m x y t : Int) (h : x * y - 1 = m * t) : MatEqMod m (mmI 1 [[x]] [[y]]) (idI 1) :=
  ⟨rfl, fun i kk => match i, kk with
    | 0, 0 => ⟨t, (by lib_int : x * y + 0 - 1 = x * y - 1).trans h⟩
    | 0, _ + 1 => ⟨0, by show (0 : Int) - 0 = m * 0; lib_int⟩
    | _ + 1, _ => ⟨0, by show (0 : Int) - 0 = m * 0; lib_int⟩⟩

/-- [[x]] ≡ [[y]] when x − y = m t. -/
theorem matEq1 (m x y t : Int) (h : x - y = m * t) : MatEqMod m [[x]] [[y]] :=
  ⟨rfl, fun i kk => match i, kk with
    | 0, 0 => ⟨t, h⟩
    | 0, _ + 1 => ⟨0, by show (0 : Int) - 0 = m * 0; lib_int⟩
    | _ + 1, _ => ⟨0, by show (0 : Int) - 0 = m * 0; lib_int⟩⟩

theorem homP (j k : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ a b c : Nat, ∀ ha : a < (CycPkGal.galPk j k hp).G.length,
    ∀ hb : b < (CycPkGal.galPk j k hp).G.length, ∀ hc : c < (CycPkGal.galPk j k hp).G.length,
    IsComp ((CycPkGal.galPk j k hp).G.get ⟨a, ha⟩) ((CycPkGal.galPk j k hp).G.get ⟨b, hb⟩)
      ((CycPkGal.galPk j k hp).G.get ⟨c, hc⟩) →
      MatEqMod (Int.ofNat ((j + 1 + 1) ^ (k + 1))) (rhoP j k hp c) (mmI 1 (rhoP j k hp a) (rhoP j k hp b)) :=
  fun a b c ha hb hc h =>
  match rho_get j k hp a ha, rho_get j k hp b hb, rho_get j k hp c hc with
  | ⟨ea, _, hsa, hda, ra⟩, ⟨eb, _, hsb, hdb, rb⟩, ⟨ec, _, hsc, hdc, rc⟩ =>
    match comp_idxP j k hp _ _ _ ea eb ec hsa hda hsb hdb hsc hdc h with
    | ⟨t, ht⟩ => by
      rw [ra, rb, rc]
      exact mat1m _ _ _ _ t ht

/-- the inverse of (a): b (1 + v + … + v^k), ab = 1 − v. -/
theorem invP' (j k : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ i, i < (CycPkGal.galPk j k hp).G.length →
    Exists fun B : Mat => SqDims 1 B ∧
      MatEqMod (Int.ofNat ((j + 1 + 1) ^ (k + 1))) (mmI 1 (rhoP j k hp i) B) (idI 1) ∧
      MatEqMod (Int.ofNat ((j + 1 + 1) ^ (k + 1))) (mmI 1 B (rhoP j k hp i)) (idI 1) := fun i hi =>
  match rho_get j k hp i hi with
  | ⟨e, hr, _, _, re⟩ =>
    match CycPkGal.invP j hp e hr with
    | ⟨b, t, hab⟩ => by
      have hab' : Int.ofNat e * Int.ofNat b = 1 + Int.ofNat (j + 1 + 1) * Int.ofNat t := congrArg Int.ofNat hab
      have g := geoI (Int.ofNat (j + 1 + 1) * -Int.ofNat t) k
      rw [pow_mulI, ofPowI] at g
      have key : Int.ofNat e * (Int.ofNat b * gI (Int.ofNat (j + 1 + 1) * -Int.ofNat t) k) - 1
          = Int.ofNat ((j + 1 + 1) ^ (k + 1)) * -(ipw (-Int.ofNat t) (k + 1)) := by
        rw [(by lib_int : Int.ofNat e * (Int.ofNat b * gI (Int.ofNat (j + 1 + 1) * -Int.ofNat t) k) - 1
            = Int.ofNat e * Int.ofNat b * gI (Int.ofNat (j + 1 + 1) * -Int.ofNat t) k - 1), hab',
          (by lib_int : (1 + Int.ofNat (j + 1 + 1) * Int.ofNat t) = (1 - Int.ofNat (j + 1 + 1) * -Int.ofNat t)), g]
        generalize Int.ofNat ((j + 1 + 1) ^ (k + 1)) = A
        generalize ipw (-Int.ofNat t) (k + 1) = B
        lib_int
      rw [re]
      exact ⟨[[Int.ofNat b * gI (Int.ofNat (j + 1 + 1) * -Int.ofNat t) k]], CycChi.dims1 _,
        mat1i _ _ _ _ key,
        mat1i _ _ _ _ ((by lib_int : Int.ofNat b * gI (Int.ofNat (j + 1 + 1) * -Int.ofNat t) k * Int.ofNat e - 1
            = Int.ofNat e * (Int.ofNat b * gI (Int.ofNat (j + 1 + 1) * -Int.ofNat t) k) - 1).trans key)⟩

/-- **the level k representation**: Gal(ℚ(ζ_(p^(k+1)))/ℚ) → (ℤ/p^(k+1))^×, σ_a ↦ a. -/
def levP (j k : Nat) (hp : PrimeN (j + 1 + 1)) : LevelRep NFQ.nfQ (j + 1 + 1) 1 (k + 1) where
  L := CycPk.nfCycPk j k hp
  ι := CycPkFrob.embQPk j k hp
  gal := CycPkGal.galPk j k hp
  rho := rhoP j k hp
  dims := fun _ => CycChi.dims1 _
  inv := invP' j k hp
  hom := homP j k hp

section
variable {R : Type} (K : DetChain.CRing R)

theorem hgs_one (X : R) : ∀ n, CycRoots.hgs K X K.one n = gs K X n
  | 0 => rfl
  | n + 1 => by
    rw [gs_front K X n]
    show K.add (Frobenius.pw K K.one n) (K.mul X (CycRoots.hgs K X K.one n)) = _
    rw [hgs_one X n, CycRoots.pw_one]
end

/-- **ζ_(p^(k+1)) ↦ ζ_(p^(k+2))^p**. -/
def embS (j k : Nat) (hp : PrimeN (j + 1 + 1)) : Emb (CycPk.nfCycPk j k hp) (CycPk.nfCycPk j (k + 1) hp) :=
  ⟨mono (j + 1 + 1), 1, Nat.le_refl 1,
    NFQuot.zin_peq (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) _ _ (fun i => cf_nz _ i)
      (NFQuot.zin_of_mk (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) (nz (hcomp (CycPkFrob.F j k) (mono (j + 1 + 1)) (Int.ofNat 1))) (by
        show NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) (nz (hcomp (CycPkFrob.F j k) (mono (j + 1 + 1)) (Int.ofNat 1))) = ((NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)))).zero
        have h1 : NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) (nz (hcomp (CycPkFrob.F j k) (mono (j + 1 + 1)) (Int.ofNat 1)))
            = CycRoots.hgs (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y) (j + 1 + 1)) ((j + 1 + 1) ^ k))
              (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) (cst (Int.ofNat 1))) ((j + 1 + 1) ^ k)) (j + 1 + 1) := by
          rw [HomEv.hcomp_phi j k (mono (j + 1 + 1)) 1, CycPkGal.mhgsN, NFCl.mpw, NFCl.mpw, nz_mono, NFCl.mpw]
        have h3 := CycPkFrob.clPhi j (k + 1)
        have hone : NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) (cst (Int.ofNat 1)) = ((NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)))).one := rfl
        rw [CycPkOrd.mgsN, NFCl.mpw] at h3
        rw [h1, hone, CycRoots.pw_one, hgs_one, CycRoots.pw_pw,
          (nmul_comm _ _ : (j + 1 + 1) * (j + 1 + 1) ^ k = (j + 1 + 1) ^ (k + 1))]
        exact h3))⟩

/-- **Restricts (ζ ↦ ζ^p) σ_a σ_b ⇒ a ≡ b mod p^(k+1)**. -/
theorem restr_idxP (j k : Nat) (hp : PrimeN (j + 1 + 1)) (σ : Aut (CycPk.nfCycPk j (k + 1) hp)) (τ : Aut (CycPk.nfCycPk j k hp))
    (a b : Nat) (hs : σ.s = mono a) (hd : σ.d = 1) (ht : τ.s = mono b) (htd : τ.d = 1) (h : Restricts (embS j k hp) σ τ) :
    Exists fun t : Int => Int.ofNat a - Int.ofNat b = Int.ofNat ((j + 1 + 1) ^ k * (j + 1 + 1)) * t := by
  have h2 : ZeroIn (CycPkFrob.F j (k + 1)) (addZ (scZ ((Int.ofNat 1) ^ (τ.s.length - 1) * Int.ofNat τ.d) (hcomp (mono (j + 1 + 1)) σ.s (Int.ofNat σ.d)))
      (negZ (scZ ((Int.ofNat σ.d) ^ ((mono (j + 1 + 1)).length - 1) * Int.ofNat 1) (hcomp τ.s (mono (j + 1 + 1)) (Int.ofNat 1))))) := h
  rw [hs, hd, ht, htd] at h2
  have e := cl_eqP j (k + 1) _ _ _ _ (by (rw [ipow1]) <;> rfl) (by (rw [ipow1]) <;> rfl) h2
  have hl : nz (hcomp (mono (j + 1 + 1)) (mono a) (Int.ofNat 1))
      = polyR.mul (Frobenius.pw polyR (nz (mono a)) 0) (Frobenius.pw polyR (nz (mono a)) (j + 1 + 1)) :=
    CycChi.hcomp_mono (mono a) (j + 1 + 1) 0
  have hr : nz (hcomp (mono b) (mono (j + 1 + 1)) (Int.ofNat 1))
      = polyR.mul (Frobenius.pw polyR (nz (mono (j + 1 + 1))) 0) (Frobenius.pw polyR (nz (mono (j + 1 + 1))) b) :=
    CycChi.hcomp_mono (mono (j + 1 + 1)) b 0
  rw [hl, hr, nz_mono, nz_mono, NFCl.mmul, NFCl.mmul,
    NFCl.mpw (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) (Frobenius.pw polyR Y a) (j + 1 + 1), NFCl.mpw (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) (Frobenius.pw polyR Y a) 0,
    NFCl.mpw (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) (Frobenius.pw polyR Y (j + 1 + 1)) b, NFCl.mpw (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) (Frobenius.pw polyR Y (j + 1 + 1)) 0,
    NFCl.mpw (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y a, NFCl.mpw (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y (j + 1 + 1)] at e
  have e2 : Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y) (j + 1 + 1)) a
      = Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y) (j + 1 + 1)) b := by
    rw [CycRoots.pw_pw, CycRoots.pw_pw, (nmul_comm _ _ : (j + 1 + 1) * a = a * (j + 1 + 1)), ← CycRoots.pw_pw, ← CycRoots.pw_pw]
    have l1 : (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y) a) (j + 1 + 1))
        = (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))).mul (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y) a) 0) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y) a) (j + 1 + 1)) := by
      show _ = (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))).mul (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))).one _
      lib_ring
    have l2 : (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y) (j + 1 + 1)) b)
        = (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))).mul (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y) (j + 1 + 1)) 0) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y) (j + 1 + 1)) b) := by
      show _ = (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))).mul (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))).one _
      lib_ring
    exact l1.trans (e.trans l2.symm)
  match CycPkGal.npS j k with
  | ⟨n, hn⟩ =>
    have hw' : Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y) (j + 1 + 1)) (n + 1) = ((NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)))).one := by
      rw [← hn, CycRoots.pw_pw, (by generalize (j + 1 + 1) ^ k = Q; lib_nat :
        (j + 1 + 1) * ((j + 1 + 1) ^ k * (j + 1 + 1)) = ((j + 1 + 1) ^ k * (j + 1 + 1)) * (j + 1 + 1))]
      exact CycPkFrob.hw j (k + 1)
    have hd' : ∀ r1 r2, r1 < n + 1 → r2 < n + 1 → Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y) (j + 1 + 1)) r1
        = Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (Frobenius.pw (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) (NFCl.cl (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1)) Y) (j + 1 + 1)) r2 → r1 = r2 := fun r1 r2 h1 h2 ee => by
      rw [CycRoots.pw_pw, CycRoots.pw_pw] at ee
      have hb : ∀ r, r < n + 1 → (j + 1 + 1) * r < (j + 1 + 1) ^ (k + 1) * (j + 1 + 1) := fun r hr => by
        have q := mlt j r (n + 1) hr
        rw [← hn, (by generalize (j + 1 + 1) ^ k = Q; lib_nat :
          (j + 1 + 1) * ((j + 1 + 1) ^ k * (j + 1 + 1)) = ((j + 1 + 1) ^ k * (j + 1 + 1)) * (j + 1 + 1))] at q
        exact q
      have em : (j + 1 + 1) * r1 = (j + 1 + 1) * r2 := distP j (k + 1) hp _ _ (hb r1 h1) (hb r2 h2) ee
      match Nat.lt_or_ge r1 r2 with
      | Or.inl hlt => exact absurd em (Nat.ne_of_lt (mlt j r1 r2 hlt))
      | Or.inr hge => match Nat.lt_or_ge r2 r1 with
        | Or.inl hlt => exact absurd em.symm (Nat.ne_of_lt (mlt j r2 r1 hlt))
        | Or.inr hge' => exact Nat.le_antisymm hge' hge
    rw [hn]
    exact idx_mod (NFCl.RR (CycPkFrob.F j (k + 1)) (CycPkFrob.hmF j (k + 1))) _ n hw' hd' a b e2

theorem compatP (j : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ k a b : Nat,
    ∀ ha : a < (levP j (k + 1) hp).gal.G.length, ∀ hb : b < (levP j k hp).gal.G.length,
    Restricts (embS j k hp) ((levP j (k + 1) hp).gal.G.get ⟨a, ha⟩) ((levP j k hp).gal.G.get ⟨b, hb⟩) →
      MatEqMod (Int.ofNat ((j + 1 + 1) ^ (k + 1))) ((levP j (k + 1) hp).rho a) ((levP j k hp).rho b) :=
  fun k a b ha hb h =>
  match rho_get j (k + 1) hp a ha, rho_get j k hp b hb with
  | ⟨ea, _, hsa, hda, ra⟩, ⟨eb, _, hsb, hdb, rb⟩ =>
    match restr_idxP j k hp _ _ ea eb hsa hda hsb hdb h with
    | ⟨t, ht⟩ => by
      show MatEqMod _ (rhoP j (k + 1) hp a) (rhoP j k hp b)
      rw [ra, rb]
      exact matEq1 _ _ _ t ht

/-- **the p-adic cyclotomic character** G_ℚ → GL_1(ℤ_p), as the compatible family σ_a ↦ a mod p^(k+1). -/
def rhoCyc (j : Nat) (hp : PrimeN (j + 1 + 1)) : GalRepL NFQ.nfQ (j + 1 + 1) 1 where
  lev := fun k => levP j k hp
  j := fun k => embS j k hp
  over := fun _ => fun _ => rfl
  compat := compatP j hp

end CycPkRep

#print axioms CycPkRep.ofAdd
#print axioms CycPkRep.ofMul
#print axioms CycPkRep.ipw
#print axioms CycPkRep.ofPowI
#print axioms CycPkRep.pow_mulI
#print axioms CycPkRep.gI
#print axioms CycPkRep.geoI
#print axioms CycPkRep.pw_red
#print axioms CycPkRep.idx_mod
#print axioms CycPkRep.mlt
#print axioms CycPkRep.distP
#print axioms CycPkRep.idxP
#print axioms CycPkRep.cl_eqP
#print axioms CycPkRep.comp_idxP
#print axioms CycPkRep.nthO
#print axioms CycPkRep.nth_get
#print axioms CycPkRep.len_mono
#print axioms CycPkRep.exO
#print axioms CycPkRep.rhoP
#print axioms CycPkRep.range2
#print axioms CycPkRep.rho_get
#print axioms CycPkRep.mat1m
#print axioms CycPkRep.mat1i
#print axioms CycPkRep.matEq1
#print axioms CycPkRep.homP
#print axioms CycPkRep.invP'
#print axioms CycPkRep.levP
#print axioms CycPkRep.hgs_one
#print axioms CycPkRep.embS
#print axioms CycPkRep.restr_idxP
#print axioms CycPkRep.compatP
#print axioms CycPkRep.rhoCyc
