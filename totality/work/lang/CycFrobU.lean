/-
  lang/CycFrobU — uniqueness of Frobenius in Gal(ℚ(ζ_p)/ℚ) at a prime 𝔓 = (ℓ, H) over ℓ ≠ p (tool E2 of P1e').
  Elements u ∈ ℤ[y] with u ≡ 0 (mod ℓ, H) form an ideal I containing Φ_p (Iz, iz_add, iz_neg, iz_mul, iz_phi).
  If σ_b and σ_c are both Frobenius elements, y^b − y^c ∈ I; multiplying by y^e (e + b = p) and using y^p − 1 ∈ I
  gives y^k − 1 ∈ I (k = c − b), then y − 1 ∈ I (k k' = 1 + p t), then p = Φ_p(1) ∈ I
  (Φ_p(y) = p + (y − 1) Σ_(k<p) Φ_k(y)), so ℓ | p (ConstMod), impossible.
    Iz, iz_add, iz_neg, iz_mul, iz_eq      the ideal (ℓ, H)
    ss, gs_split                           Σ_(k<n) x^k = n + (x − 1) Σ_(k<n) Σ_(i<k) x^i
    hdv, iz_phi, iz_pm1, iz_frob           Φ_p, y^p − 1 and the Frobenius conditions lie in I
    ndvd                                   ℓ ∤ p for primes ℓ ≠ p
    not_one, not_ym1, not_pow, not_diff    p ∉ I; y − 1 ∉ I; y^k − 1 ∉ I for 1 ≤ k < p; y^c − y^b ∉ I
    frob_uniq                              Frob 𝔓 σ_b ∧ Frob 𝔓 σ_c ⇒ b = c
  Lean 4 core plus lang/CycAll, lang/FrobUniq, lang/CycChi; proofs by hand (lib_ring), no axioms.
-/
import lang.CycAll
import lang.FrobUniq
import lang.CycChi

namespace CycFrobU

open NumField ZPDeg ZPDeg2 ZPRed ZPRed2 ZPRed3 GalFin ZPRing PDiv CycAut QuotRing NFQuot ZPMod CycAll

/-- u ≡ 0 modulo (ℓ, H). -/
def Iz (ℓ : Nat) (H : ZP) (u : T) : Prop := ZeroModP ℓ H u.1

theorem iz_add (ℓ : Nat) (H : ZP) (u w : T) (hu : Iz ℓ H u) (hw : Iz ℓ H w) : Iz ℓ H (polyR.add u w) :=
  FrobUniq.zmp_lin ℓ H 1 1 u.1 w.1 _ (fun i => (cfA u w i).trans (by lib_int)) hu hw

theorem iz_neg (ℓ : Nat) (H : ZP) (u : T) (hu : Iz ℓ H u) : Iz ℓ H (polyR.neg u) :=
  FrobUniq.zmp_lin ℓ H (-1) 0 u.1 u.1 _ (fun i => (cfN u i).trans (by lib_int)) hu hu

theorem iz_mul (ℓ : Nat) (H : ZP) (w u : T) (hu : Iz ℓ H u) : Iz ℓ H (polyR.mul w u) :=
  FrobUniq.zmp_mulr ℓ H u.1 w.1 _ (fun i => (cfM w u i).trans (mul_comm_cf _ _ i)) hu

theorem iz_eq (ℓ : Nat) (H : ZP) (u w : T) (e : u = w) (hu : Iz ℓ H u) : Iz ℓ H w := by
  rw [← e]
  exact hu

section gen
variable {R : Type} (K : DetChain.CRing R)

/-- Σ_(k<n) Σ_(i<k) x^i. -/
def ss (x : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (ss x n) (gs K x n)

/-- Σ_(k<n) x^k = Σ_(k<n) 1 + (x − 1) Σ_(k<n) Σ_(i<k) x^i. -/
theorem gs_split (x : R) : ∀ n, gs K x n = K.add (gs K K.one n) (K.mul (K.add x (K.neg K.one)) (ss K x n))
  | 0 => show K.zero = K.add K.zero (K.mul (K.add x (K.neg K.one)) K.zero) by lib_ring
  | n + 1 => by
    have ih := gs_split x n
    have g := geo K x n
    have hp : Frobenius.pw K x n = K.add (K.mul (K.add x (K.neg K.one)) (gs K x n)) K.one := by
      rw [g]
      lib_ring
    show K.add (gs K x n) (Frobenius.pw K x n)
      = K.add (K.add (gs K K.one n) (Frobenius.pw K K.one n))
          (K.mul (K.add x (K.neg K.one)) (K.add (ss K x n) (gs K x n)))
    rw [CycRoots.pw_one, hp, ih]
    lib_ring

end gen

section prime
variable (j : Nat) (hp : PrimeN (j + 1 + 1)) (v : Place NFQ.nfQ)
  (Pa : PrimeAbove NFQ.nfQ (CycloIrr.nfCyc j hp) (embQC j hp) v)

theorem hdv : DvdMod v.p Pa.P.g (CycloIrr.rep (j + 1 + 1)) := by
  rw [← Pa.samep]
  exact Pa.P.dvd

theorem iz_phi : Iz v.p Pa.P.g (nz (CycloIrr.rep (j + 1 + 1))) :=
  FrobUniq.zmp_lin v.p Pa.P.g 1 0 _ _ _ (fun i => (cf_nz _ i).trans (by lib_int))
    (FrobUniq.zmp_of_dvd _ _ _ (hdv j hp v Pa)) (FrobUniq.zmp_of_dvd _ _ _ (hdv j hp v Pa))

/-- y^p − 1 ∈ I. -/
theorem iz_pm1 : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y (j + 1 + 1)) (polyR.neg polyR.one)) :=
  iz_eq _ _ _ _ (by rw [nz_rep, geo polyR Y (j + 1 + 1)])
    (iz_mul _ _ (polyR.add Y (polyR.neg polyR.one)) _ (iz_phi j hp v Pa))

/-- the Frobenius condition for σ with s = y^b, d = 1. -/
theorem iz_frob (σ : Aut (CycloIrr.nfCyc j hp)) (b : Nat) (hs : σ.s = CycAut.mono b) (hd : σ.d = 1)
    (hF : Frob Pa σ) :
    Iz v.p Pa.P.g (polyR.add (nz (CycAut.mono b)) (polyR.neg (nz (powZ [0, 1] (normP v))))) := by
  have h2 : ZeroModP v.p Pa.P.g (addZ σ.s (negZ (scZ (Int.ofNat σ.d) (powZ [0, 1] (normP v))))) := hF.2
  rw [hs, hd] at h2
  have h3 : ZeroModP v.p Pa.P.g (addZ (CycAut.mono b) (negZ (scZ 1 (powZ [0, 1] (normP v))))) := h2
  exact FrobUniq.zmp_lin v.p Pa.P.g 1 0 _ _ _ (fun i =>
    (cfA (nz (CycAut.mono b)) (polyR.neg (nz (powZ [0, 1] (normP v)))) i).trans
      ((congrArg (fun z => cf (nz (CycAut.mono b)).1 i + z) (cfN (nz (powZ [0, 1] (normP v))) i)).trans
        (by rw [cf_nz, cf_nz, cf_addZ, cf_negZ, cf_scZ]; lib_int))) h3 h3

end prime

/-- ℓ ∤ p for primes ℓ ≠ p. -/
theorem ndvd (P L : Nat) (hP : PrimeN P) (hL : 2 ≤ L) (hne : L = P → False) (t : Int)
    (h : Int.ofNat P = Int.ofNat L * t) : False := by
  cases t with
  | ofNat t' =>
    have h' : P = L * t' := Int.ofNat.inj (show Int.ofNat P = Int.ofNat (L * t') from h)
    match hP.2 L t' h'.symm with
    | Or.inl e =>
      rw [e] at hL
      exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hL)
    | Or.inr e =>
      rw [e] at h'
      exact hne (h'.trans (by lib_nat : L * 1 = L)).symm
  | negSucc t' =>
    match ZPRed2.le_ex hL with
    | ⟨d, hd⟩ =>
      rw [hd] at h
      exact Int.noConfusion h

section prime2
variable (j : Nat) (hp : PrimeN (j + 1 + 1)) (v : Place NFQ.nfQ)
  (Pa : PrimeAbove NFQ.nfQ (CycloIrr.nfCyc j hp) (embQC j hp) v) (hne : v.p = j + 1 + 1 → False)

include hne in
/-- p ∉ (ℓ, H). -/
theorem not_one (h : Iz v.p Pa.P.g (cst (Int.ofNat (j + 1 + 1)))) : False :=
  match h, ZPRed2.le_ex Pa.P.irr.2.1 with
  | ⟨W, hW⟩, ⟨n, hn⟩ =>
    match ConstMod.const_mod (Int.ofNat v.p) Pa.P.g Pa.P.irr.1 n hn (Int.ofNat (j + 1 + 1)) W (fun i =>
        match hW i with
        | ⟨t, ht⟩ => ⟨t, by
            rw [← cf_nz [Int.ofNat (j + 1 + 1)] i]
            exact ht⟩) with
    | ⟨t, ht⟩ => ndvd (j + 1 + 1) v.p hp v.prime.1 hne t ht

include hne in
/-- y − 1 ∉ (ℓ, H). -/
theorem not_ym1 (h : Iz v.p Pa.P.g (polyR.add Y (polyR.neg polyR.one))) : False :=
  not_one j hp v Pa hne (iz_eq _ _ _ _ (by
      rw [nz_rep, gs_split polyR Y (j + 1 + 1), gs_one]
      lib_ring)
    (iz_add _ _ _ _ (iz_phi j hp v Pa) (iz_neg _ _ _ (iz_mul _ _ (ss polyR Y (j + 1 + 1)) _ h))))

include hne in
/-- y^k − 1 ∉ (ℓ, H) for 1 ≤ k < p. -/
theorem not_pow (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ j + 1)
    (h : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y k) (polyR.neg polyR.one))) : False :=
  match CycSig.inv_mod j hp k hk1 (Nat.lt_succ_of_le hk) with
  | ⟨b, t, hab⟩ =>
    have hA : Frobenius.pw polyR (Frobenius.pw polyR Y k) b
        = polyR.mul Y (Frobenius.pw polyR (Frobenius.pw polyR Y (j + 1 + 1)) t) := by
      rw [CycRoots.pw_pw polyR Y k b, hab, CycRoots.pw_add polyR Y 1 ((j + 1 + 1) * t),
        ← CycRoots.pw_pw polyR Y (j + 1 + 1) t]
      show polyR.mul (polyR.mul polyR.one Y) _ = _
      lib_ring
    have I1 : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR (Frobenius.pw polyR Y k) b) (polyR.neg polyR.one)) :=
      iz_eq _ _ _ _ (by rw [← geo polyR (Frobenius.pw polyR Y k) b]; lib_ring)
        (iz_mul _ _ (gs polyR (Frobenius.pw polyR Y k) b) _ h)
    have I2 : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR (Frobenius.pw polyR Y (j + 1 + 1)) t) (polyR.neg polyR.one)) :=
      iz_eq _ _ _ _ (by rw [← geo polyR (Frobenius.pw polyR Y (j + 1 + 1)) t]; lib_ring)
        (iz_mul _ _ (gs polyR (Frobenius.pw polyR Y (j + 1 + 1)) t) _ (iz_pm1 j hp v Pa))
    not_ym1 j hp v Pa hne (iz_eq _ _ _ _ (by rw [hA]; lib_ring)
      (iz_add _ _ _ _ I1 (iz_neg _ _ _ (iz_mul _ _ Y _ I2))))

include hne in
/-- y^c − y^b ∈ (ℓ, H) with b < c < p is impossible. -/
theorem not_diff (b c : Nat) (hbc : b < c) (hc : c ≤ j + 1)
    (h : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y c) (polyR.neg (Frobenius.pw polyR Y b)))) : False :=
  match ZPRed2.le_ex hbc, ZPRed2.le_ex (show b ≤ j + 1 + 1 from Nat.le_trans (Nat.le_of_lt hbc) (Nat.le_trans hc (Nat.le_succ (j + 1)))) with
  | ⟨k, hk⟩, ⟨e, hpe⟩ =>
    have hck : c = b + (k + 1) := hk.trans (by lib_nat)
    have hk1c : k + 1 ≤ c := Nat.le.intro (show k + 1 + b = c by rw [hck]; lib_nat)
    have hp' : Iz v.p Pa.P.g (polyR.add (polyR.mul (Frobenius.pw polyR Y e) (Frobenius.pw polyR Y b))
        (polyR.neg polyR.one)) :=
      iz_eq _ _ _ _ (by rw [hpe, CycRoots.pw_add polyR Y e b]) (iz_pm1 j hp v Pa)
    have h' : Iz v.p Pa.P.g (polyR.add (polyR.mul (Frobenius.pw polyR Y b) (Frobenius.pw polyR Y (k + 1)))
        (polyR.neg (Frobenius.pw polyR Y b))) :=
      iz_eq _ _ _ _ (by rw [hck, CycRoots.pw_add polyR Y b (k + 1)]) h
    not_pow j hp v Pa hne (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_trans hk1c hc)
      (iz_eq _ _ _ _ (by lib_ring)
        (iz_add _ _ _ _ (iz_mul _ _ (Frobenius.pw polyR Y e) _ h')
          (iz_neg _ _ _ (iz_mul _ _ (polyR.add (Frobenius.pw polyR Y (k + 1)) (polyR.neg polyR.one)) _ hp'))))

include hne in
/-- **Frobenius is unique**: Frob 𝔓 σ_b ∧ Frob 𝔓 σ_c ⇒ b = c (b, c < p, ℓ ≠ p). -/
theorem frob_uniq (σ τ : Aut (CycloIrr.nfCyc j hp)) (b c : Nat) (hs : σ.s = CycAut.mono b) (hd : σ.d = 1)
    (ht : τ.s = CycAut.mono c) (htd : τ.d = 1) (hb : b ≤ j + 1) (hc : c ≤ j + 1)
    (Fb : Frob Pa σ) (Fc : Frob Pa τ) : b = c :=
  have d : Iz v.p Pa.P.g (polyR.add (Frobenius.pw polyR Y b) (polyR.neg (Frobenius.pw polyR Y c))) :=
    iz_eq _ _ _ _ (by rw [nz_mono, nz_mono]; lib_ring)
      (iz_add _ _ _ _ (iz_frob j hp v Pa σ b hs hd Fb) (iz_neg _ _ _ (iz_frob j hp v Pa τ c ht htd Fc)))
  match Nat.lt_or_ge b c with
  | Or.inl hbc => (not_diff j hp v Pa hne b c hbc hc (iz_eq _ _ _ _ (by lib_ring) (iz_neg _ _ _ d))).elim
  | Or.inr hge => match Nat.lt_or_ge c b with
    | Or.inl hcb => (not_diff j hp v Pa hne c b hcb hb d).elim
    | Or.inr hge' => Nat.le_antisymm hge' hge

end prime2

end CycFrobU

#print axioms CycFrobU.Iz
#print axioms CycFrobU.iz_add
#print axioms CycFrobU.iz_neg
#print axioms CycFrobU.iz_mul
#print axioms CycFrobU.iz_eq
#print axioms CycFrobU.ss
#print axioms CycFrobU.gs_split
#print axioms CycFrobU.hdv
#print axioms CycFrobU.iz_phi
#print axioms CycFrobU.iz_pm1
#print axioms CycFrobU.iz_frob
#print axioms CycFrobU.ndvd
#print axioms CycFrobU.not_one
#print axioms CycFrobU.not_ym1
#print axioms CycFrobU.not_pow
#print axioms CycFrobU.not_diff
#print axioms CycFrobU.frob_uniq
