/-
  lang/QdFrob — Frobenius in Gal(ℚ(√d)/ℚ) at a prime 𝔓 = (p, H) over an odd prime p ∤ 2d (P1g3, P1g4).
  With p = 2h + 1, y^p = (y²)^h y and y² = (y² − d) + d, so y^p ≡ d^h y (mod 𝔓) (hgeo). If p | d^h − 1 then
  y − y^p ∈ 𝔓 and id is a Frobenius element; if p | d^h + 1 then −y − y^p ∈ 𝔓 and conj is. Both at once give
  2y ∈ 𝔓, so 2d = 2y² − 2(y² − d) ∈ 𝔓 and p | 2d (ConstMod).
    hdvD, iz_f, iz_cst, iz_const, yN   y² − d ∈ 𝔓; multiples of p lie in 𝔓; constants in 𝔓 are multiples of p
    cst_add, cst_sub, cst_ipw, pY, hyy, pw_split   identities in ℤ[y]
    frob_of_iz, iz_of_frob         Frob 𝔓 σ for σ = (y ↦ ±y) as a membership in 𝔓
    frob_id, frob_conj             the two cases of Euler's dichotomy
    frob_uniq                      id and conj are not both Frobenius elements
  Lean 4 core plus lang/QdAut, lang/QdEuler, lang/CycFrobU, lang/MatchI; proofs by hand (lib_ring), no axioms.
-/
import lang.QdAut
import lang.QdEuler
import lang.CycFrobU
import lang.MatchI

namespace QdFrob

open NumField ZPDeg ZPDeg2 ZPRed GalFin ZPRing PDiv CycAut ZPMod QdNF QdAut CycFrobU QdEuler

theorem iz_cst (p : Nat) (H : ZP) (c t : Int) (h : c = Int.ofNat p * t) : Iz p H (cst c) :=
  ⟨[], fun i => match i with
    | 0 => ⟨t, by
        show cf (nz [c]).1 0 - cf (mulZ H []) 0 = _
        rw [cf_nz, mul_nil_right]
        show c - 0 = _
        rw [h]
        lib_int⟩
    | i + 1 => ⟨0, by
        show cf (nz [c]).1 (i + 1) - cf (mulZ H []) (i + 1) = _
        rw [cf_nz, mul_nil_right]
        show cf [] i - 0 = _
        rw [cf_nil]
        lib_int⟩⟩

theorem cst_add (a b : Int) : cst (a + b) = polyR.add (cst a) (cst b) := eqT _ _ fun i => by
  show cf (nz [a + b]).1 i = cf (ZPRing.add (nz [a]) (nz [b])).1 i
  rw [cfA, cf_nz, cf_nz, cf_nz]
  cases i with
  | zero => rfl
  | succ i =>
    show cf [] i = cf [] i + cf [] i
    rw [cf_nil]
    lib_int

theorem cst_sub (a b : Int) : cst (a - b) = polyR.add (cst a) (polyR.neg (cst b)) := by
  rw [← cst_neg, ← cst_add]
  exact congrArg cst (by lib_int)

theorem cst_ipw (c : Int) : ∀ n, cst (QdEuler.ipw c n) = Frobenius.pw polyR (cst c) n
  | 0 => rfl
  | n + 1 => by
    show cst (QdEuler.ipw c n * c) = polyR.mul (Frobenius.pw polyR (cst c) n) (cst c)
    rw [cst_mul, cst_ipw c n]

/-- y^(2h+1) = (y²)^h y. -/
theorem pY : ∀ h : Nat, Frobenius.pw polyR Y (h + h + 1) = polyR.mul (Frobenius.pw polyR (polyR.mul Y Y) h) Y
  | 0 => rfl
  | h + 1 => by
    rw [(by lib_nat : h + 1 + (h + 1) + 1 = (h + h + 1) + 1 + 1)]
    show polyR.mul (polyR.mul (Frobenius.pw polyR Y (h + h + 1)) Y) Y
      = polyR.mul (polyR.mul (Frobenius.pw polyR (polyR.mul Y Y) h) (polyR.mul Y Y)) Y
    rw [pY h]
    lib_ring

theorem hyy (d : Int) : polyR.add (polyR.mul Y Y) (polyR.neg (cst d)) = nz (fD d) := by
  rw [nzf, cst_neg]
  lib_ring

/-- (y²)^h = d^h + (y² − d) G. -/
theorem pw_split (d : Int) (h : Nat) : Frobenius.pw polyR (polyR.mul Y Y) h
    = polyR.add (Frobenius.pw polyR (cst d) h)
        (polyR.mul (polyR.add (polyR.mul Y Y) (polyR.neg (cst d))) (CycRoots.hgs polyR (polyR.mul Y Y) (cst d) h)) := by
  rw [CycRoots.hgeo]
  lib_ring

/-- σ = (y ↦ t) with denominator 1 is a Frobenius element when t − y^N ∈ 𝔓. -/
theorem frob_of_iz {F L : NF} {ι : Emb F L} {v : Place F} (Pa : PrimeAbove F L ι v) (σ : Aut L) (t : ZP)
    (hs : σ.s = t) (hd1 : σ.d = 1)
    (hI : Iz v.p Pa.P.g (polyR.add (nz t) (polyR.neg (nz (powZ [0, 1] (normP v)))))) : Frob Pa σ := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hd1] at hk
    match k, hk with
    | 0, hk => exact Nat.noConfusion hk
    | k + 1, hk =>
      match ZPRed2.le_ex v.prime.1 with
      | ⟨c, hc⟩ =>
        have hk2 : 1 = v.p * k + v.p := hk
        rw [hc] at hk2
        exact Nat.noConfusion (Nat.succ.inj (hk2.trans (by lib_nat : (c + 2) * k + (c + 2) = ((c + 2) * k + c) + 1 + 1)))
  · show ZeroModP v.p Pa.P.g (addZ σ.s (negZ (scZ (Int.ofNat σ.d) (powZ [0, 1] (normP v)))))
    rw [hs, hd1]
    exact FrobUniq.zmp_lin v.p Pa.P.g 1 0 _ _ _ (fun i =>
      (by rw [cf_addZ, cf_negZ, cf_scZ, one_ofNat, ← cf_nz t i, ← cf_nz (powZ [0, 1] (normP v)) i]; lib_int :
        cf (addZ t (negZ (scZ (Int.ofNat 1) (powZ [0, 1] (normP v))))) i
          = 1 * (cf (nz t).1 i + -cf (nz (powZ [0, 1] (normP v))).1 i)
            + 0 * (cf (nz t).1 i + -cf (nz (powZ [0, 1] (normP v))).1 i)).trans
      (congrArg (fun z => 1 * z + 0 * z)
        ((cfA (nz t) (polyR.neg (nz (powZ [0, 1] (normP v)))) i).trans
          (congrArg (fun z => cf (nz t).1 i + z) (cfN (nz (powZ [0, 1] (normP v))) i))).symm)) hI hI

/-- Frob 𝔓 σ for σ = (y ↦ t), denominator 1, gives t − y^N ∈ 𝔓. -/
theorem iz_of_frob {F L : NF} {ι : Emb F L} {v : Place F} (Pa : PrimeAbove F L ι v) (σ : Aut L) (t : ZP)
    (hs : σ.s = t) (hd1 : σ.d = 1) (hF : Frob Pa σ) :
    Iz v.p Pa.P.g (polyR.add (nz t) (polyR.neg (nz (powZ [0, 1] (normP v))))) := by
  have h2 : ZeroModP v.p Pa.P.g (addZ σ.s (negZ (scZ (Int.ofNat σ.d) (powZ [0, 1] (normP v))))) := hF.2
  rw [hs, hd1] at h2
  exact FrobUniq.zmp_lin v.p Pa.P.g 1 0 _ _ _ (fun i =>
    ((cfA (nz t) (polyR.neg (nz (powZ [0, 1] (normP v)))) i).trans
      (congrArg (fun z => cf (nz t).1 i + z) (cfN (nz (powZ [0, 1] (normP v))) i))).trans
      (by rw [cf_nz, cf_nz, cf_addZ, cf_negZ, cf_scZ, one_ofNat]; lib_int)) h2 h2

section
variable (d : Int) (hd : ∀ r : Int, r * r = d → False) (v : Place NFQ.nfQ)
  (Pa : PrimeAbove NFQ.nfQ (nfD d hd) (embQD d hd) v)

theorem hdvD : DvdMod v.p Pa.P.g (fD d) := by
  rw [← Pa.samep]
  exact Pa.P.dvd

theorem iz_f : Iz v.p Pa.P.g (nz (fD d)) :=
  FrobUniq.zmp_lin v.p Pa.P.g 1 0 _ _ _ (fun i => (cf_nz _ i).trans (by lib_int))
    (FrobUniq.zmp_of_dvd _ _ _ (hdvD d hd v Pa)) (FrobUniq.zmp_of_dvd _ _ _ (hdvD d hd v Pa))

/-- constants in 𝔓 are multiples of p. -/
theorem iz_const (c : Int) (h : Iz v.p Pa.P.g (cst c)) : Exists fun t : Int => c = Int.ofNat v.p * t :=
  match h, ZPRed2.le_ex Pa.P.irr.2.1 with
  | ⟨W, hW⟩, ⟨n, hn⟩ =>
    ConstMod.const_mod (Int.ofNat v.p) Pa.P.g Pa.P.irr.1 n hn c W (fun i =>
      match hW i with
      | ⟨t, ht⟩ => ⟨t, by
          rw [← cf_nz [c] i]
          exact ht⟩)

/-- y^N = y^(2h+1) ≡ d^h y + (y² − d) G y. -/
theorem yN (h : Nat) (hodd : v.p = h + h + 1) :
    nz (powZ [0, 1] (normP v)) = polyR.add (polyR.mul (cst (QdEuler.ipw d h)) Y)
      (polyR.mul (polyR.mul Y (CycRoots.hgs polyR (polyR.mul Y Y) (cst d) h)) (nz (fD d))) := by
  rw [nz_pow, MatchI.normP_eq, hodd]
  show Frobenius.pw polyR Y (h + h + 1) = _
  rw [pY, pw_split d h, hyy, cst_ipw]
  lib_ring

/-- **p | d^h − 1 ⇒ id is a Frobenius element**. -/
theorem frob_id (h : Nat) (hodd : v.p = h + h + 1) (t : Int) (ht : QdEuler.ipw d h - 1 = Int.ofNat v.p * t) :
    Frob Pa (idD d hd) :=
  frob_of_iz Pa (idD d hd) [0, 1] rfl rfl (iz_eq _ _ _ _ (by
      rw [yN d v h hodd, cst_sub]
      show polyR.add (polyR.neg (polyR.mul Y (polyR.add (cst (QdEuler.ipw d h)) (polyR.neg polyR.one))))
          (polyR.neg (polyR.mul (polyR.mul Y (CycRoots.hgs polyR (polyR.mul Y Y) (cst d) h)) (nz (fD d))))
        = polyR.add Y (polyR.neg (polyR.add (polyR.mul (cst (QdEuler.ipw d h)) Y) (polyR.mul (polyR.mul Y (CycRoots.hgs polyR (polyR.mul Y Y) (cst d) h)) (nz (fD d)))))
      lib_ring)
    (iz_add _ _ _ _ (iz_neg _ _ _ (iz_mul _ _ Y _ (iz_cst v.p Pa.P.g _ t ht)))
      (iz_neg _ _ _ (iz_mul _ _ (polyR.mul Y (CycRoots.hgs polyR (polyR.mul Y Y) (cst d) h)) _ (iz_f d hd v Pa)))))

/-- **p | d^h + 1 ⇒ conj is a Frobenius element**. -/
theorem frob_conj (h : Nat) (hodd : v.p = h + h + 1) (t : Int) (ht : QdEuler.ipw d h + 1 = Int.ofNat v.p * t) :
    Frob Pa (conjD d hd) :=
  frob_of_iz Pa (conjD d hd) [0, -1] rfl rfl (iz_eq _ _ _ _ (by
      rw [yN d v h hodd, nzc, cst_add]
      show polyR.add (polyR.neg (polyR.mul Y (polyR.add (cst (QdEuler.ipw d h)) polyR.one)))
          (polyR.neg (polyR.mul (polyR.mul Y (CycRoots.hgs polyR (polyR.mul Y Y) (cst d) h)) (nz (fD d))))
        = polyR.add (polyR.neg Y) (polyR.neg (polyR.add (polyR.mul (cst (QdEuler.ipw d h)) Y) (polyR.mul (polyR.mul Y (CycRoots.hgs polyR (polyR.mul Y Y) (cst d) h)) (nz (fD d)))))
      lib_ring)
    (iz_add _ _ _ _ (iz_neg _ _ _ (iz_mul _ _ Y _ (iz_cst v.p Pa.P.g _ t ht)))
      (iz_neg _ _ _ (iz_mul _ _ (polyR.mul Y (CycRoots.hgs polyR (polyR.mul Y Y) (cst d) h)) _ (iz_f d hd v Pa)))))

/-- **id and conj are not both Frobenius elements** when p ∤ 2d. -/
theorem frob_uniq (h2d : ∀ t : Int, 2 * d = Int.ofNat v.p * t → False)
    (F1 : Frob Pa (idD d hd)) (F2 : Frob Pa (conjD d hd)) : False :=
  have I1 := iz_of_frob Pa (idD d hd) [0, 1] rfl rfl F1
  have I2 := iz_of_frob Pa (conjD d hd) [0, -1] rfl rfl F2
  have I3' : Iz v.p Pa.P.g (polyR.add (cst d) (cst d)) := iz_eq _ _ _ _ (by
      rw [nzc, ← hyy d]
      show polyR.add (polyR.mul Y (polyR.add (polyR.add Y (polyR.neg (nz (powZ [0, 1] (normP v)))))
          (polyR.neg (polyR.add (polyR.neg Y) (polyR.neg (nz (powZ [0, 1] (normP v))))))))
        (polyR.neg (polyR.add (polyR.add (polyR.mul Y Y) (polyR.neg (cst d))) (polyR.add (polyR.mul Y Y) (polyR.neg (cst d))))) = _
      lib_ring)
    (iz_add _ _ _ _ (iz_mul _ _ Y _ (iz_add _ _ _ _ I1 (iz_neg _ _ _ I2)))
      (iz_neg _ _ _ (iz_add _ _ _ _ (iz_f d hd v Pa) (iz_f d hd v Pa))))
  have I3 : Iz v.p Pa.P.g (cst (2 * d)) := iz_eq _ _ _ _ (by
      rw [← cst_add]
      exact congrArg cst (by lib_int)) I3'
  match iz_const d hd v Pa _ I3 with
  | ⟨t, ht⟩ => h2d t ht

end

end QdFrob

#print axioms QdFrob.iz_cst
#print axioms QdFrob.cst_add
#print axioms QdFrob.cst_sub
#print axioms QdFrob.cst_ipw
#print axioms QdFrob.pY
#print axioms QdFrob.hyy
#print axioms QdFrob.pw_split
#print axioms QdFrob.frob_of_iz
#print axioms QdFrob.iz_of_frob
#print axioms QdFrob.hdvD
#print axioms QdFrob.iz_f
#print axioms QdFrob.iz_const
#print axioms QdFrob.yN
#print axioms QdFrob.frob_id
#print axioms QdFrob.frob_conj
#print axioms QdFrob.frob_uniq
