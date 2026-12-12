/-
  lang/FrobOrbit — the Frobenius orbit of θ in 𝔽_ℓ[y]/(h) has deg h distinct elements
  (LGL P2d-0, T4, Tr23c-2b: unramified levels are Galois). For a prime ℓ = j + 2:
  (generic) in a field L over ℤ/ℓ, if no monic polynomial over ℤ/ℓ of degree m, 1 ≤ m ≤ d, vanishes at θ, then
      θ^(ℓ^m) ≠ θ for 1 ≤ m ≤ d, and θ^(ℓ^a) ≠ θ^(ℓ^b) for a < b ≤ d;                          (orbit_gen, orbit_ne)
  if θ^(ℓ^m) = θ, then g = ∏_(i<m) (x − θ^(ℓ^i)) is fixed by the Frobenius on coefficients (rotation), so its
  coefficients lie in ℤ/ℓ (FixFp.fix_fp), and g(θ) = 0 with g monic of degree m.
  (quotient) in 𝔽_ℓ[y]/(h) with h = h0 :: hs irreducible of degree d + 1, no monic polynomial of degree m ≤ d
  vanishes at θ = y (reduction of a short polynomial is itself), so                               (no_low, orbit_q)
      θ^(ℓ^a) ≠ θ^(ℓ^b)  for a < b ≤ d.
    orb, orb_map, fi_inner, orb_snoc, prodLin_monic, phi_inj, lift_list, orbit_gen, orbit_ne, no_low, orbit_q
  Lean 4 core plus lang/FrobHom; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobHom

namespace FrobOrbit

open DetChain
open LibPoly (ev)
open Frobenius (pw)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot58 (mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open ResEuclid (FieldT)
open MonicD (MonicD)
open SplitField (prodLin)
open FrobHom (fi)

theorem one_add : ∀ n : Nat, 1 + n = n + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (one_add n)

section gen
variable {T : Type} (L : CRing T) (j : Nat)

/-- the orbit x, x^ℓ, …, x^(ℓ^(k−1)). -/
def orb : T → Nat → List T
  | _, 0 => []
  | x, k + 1 => x :: orb (pw L x (j + 1 + 1)) k

theorem orb_map (φ : RHom L L) (hφ : ∀ x, φ.f x = pw L x (j + 1 + 1)) : ∀ k x,
    (orb L j x k).map φ.f = orb L j (pw L x (j + 1 + 1)) k
  | 0, _ => rfl
  | k + 1, x => by
    show φ.f x :: (orb L j (pw L x (j + 1 + 1)) k).map φ.f = pw L x (j + 1 + 1) :: orb L j (pw L (pw L x (j + 1 + 1)) (j + 1 + 1)) k
    rw [hφ x, orb_map φ hφ k]

theorem fi_inner : ∀ k x, fi L j k (pw L x (j + 1 + 1)) = pw L (fi L j k x) (j + 1 + 1)
  | 0, _ => rfl
  | k + 1, x => by
    show pw L (fi L j k (pw L x (j + 1 + 1))) (j + 1 + 1) = pw L (pw L (fi L j k x) (j + 1 + 1)) (j + 1 + 1)
    rw [fi_inner k x]

theorem orb_snoc : ∀ k x, orb L j x (k + 1) = orb L j x k ++ [fi L j k x]
  | 0, _ => rfl
  | k + 1, x => by
    show x :: orb L j (pw L x (j + 1 + 1)) (k + 1) = x :: (orb L j (pw L x (j + 1 + 1)) k ++ [fi L j (k + 1) x])
    rw [orb_snoc k (pw L x (j + 1 + 1)), fi_inner L j k x]
    rfl

theorem mem_orb (x : T) (k : Nat) : x ∈ orb L j x (k + 1) := List.Mem.head _

/-- ∏ (x − r) is monic of degree |rs|. -/
theorem prodLin_monic (Z : ZTest L) : ∀ rs : List T, MonicD L (prodLin L Z rs).1 rs.length
  | [] => MonicD.monic_ext L [L.one] _ 0 (ext_symm L _ _ (ext_mk L Z [L.one])) (MonicD.one_monic L)
  | r :: rs => by
    have hl : MonicD L [L.neg r, L.one] 1 := And.intro rfl (fun i hi => by
      cases i with
      | zero => exact absurd hi (Nat.not_lt_zero 1)
      | succ i =>
        cases i with
        | zero => exact absurd hi (Nat.lt_irrefl 1)
        | succ k => cases k <;> rfl)
    have hl' := MonicD.monic_ext L _ _ 1 (ext_symm L _ _ (ext_mk L Z [L.neg r, L.one])) hl
    have hm := MonicD.mul_monic L (prodLin L Z rs).1 rs.length (prodLin_monic Z rs) 1 _ hl'
    rw [one_add] at hm
    exact MonicD.monic_ext L _ _ (rs.length + 1) (ext_symm L _ _ (ext_mk L Z _)) hm

theorem len_orb : ∀ (k : Nat) (x : T), (orb L j x k).length = k
  | 0, _ => rfl
  | k + 1, x => congrArg Nat.succ (len_orb k (pw L x (j + 1 + 1)))

/-- each r ∈ rs is a root of ∏ (x − r). -/
theorem ev_prod (FL : FieldT L) (rs : List T) (r : T) (h : r ∈ rs) : ev L (prodLin L FL.Z rs).1 r = L.zero := by
  have e : ev L (((prodLin L FL.Z rs).1).map (SplitRing.idH L).f) r = L.zero := ProdRoot.mem_root L FL rs r h
  rw [ProdRoot.map_idH] at e
  exact e

variable (φ : RHom (ZMod.ring (j + 1)) L)

theorem phi_inj (h10 : L.one = L.zero → False)
    (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (a b : ZMod.Zp (j + 1))
    (h : φ.f a = φ.f b) : a = b := by
  cases Nat.decEq a.val b.val with
  | isTrue e => exact Subtype.ext e
  | isFalse e => exact (FixFp.phi_ne L j φ h10 hpr a b (fun e' => e (congrArg Subtype.val e')) h).elim

/-- a list whose coefficients lie in the image of φ is the image of a list. -/
theorem lift_list : ∀ l : List T, (∀ i, Exists fun c => coef L l i = φ.f c) →
    Exists fun l0 : List (ZMod.Zp (j + 1)) => l0.map φ.f = l
  | [], _ => Exists.intro [] rfl
  | a :: l, h =>
    match h 0, lift_list l (fun i => h (i + 1)) with
    | ⟨c, hc⟩, ⟨l0, hl0⟩ => Exists.intro (c :: l0) (by
        show φ.f c :: l0.map φ.f = a :: l
        rw [hl0]
        exact congrArg (fun t => t :: l) hc.symm)

/-- **generic orbit bound**: θ^(ℓ^(n+1)) = θ gives a monic polynomial of degree n + 1 over ℤ/ℓ vanishing at θ. -/
theorem orbit_gen (FL : FieldT L) (h10 : L.one = L.zero → False) (hL : NoZD L)
    (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (θ : T) (n : Nat)
    (hfix : fi L j (n + 1) θ = θ) :
    Exists fun l0 : List (ZMod.Zp (j + 1)) => MonicD (ZMod.ring (j + 1)) l0 (n + 1) ∧
      ev L (l0.map φ.f) θ = L.zero := by
  have hp := FrobHom.char_of L j φ
  have hmap := orb_map L j (FrobHom.frobH L j hpr hp) (fun _ => rfl) (n + 1) θ
  have hrot : prodLin L FL.Z ((orb L j θ (n + 1)).map (FrobHom.frobH L j hpr hp).f) = prodLin L FL.Z (orb L j θ (n + 1)) := by
    rw [hmap, orb_snoc L j n (pw L θ (j + 1 + 1)), fi_inner L j n θ]
    show prodLin L FL.Z (orb L j (pw L θ (j + 1 + 1)) n ++ [fi L j (n + 1) θ])
      = prodLin L FL.Z (θ :: orb L j (pw L θ (j + 1 + 1)) n)
    rw [hfix]
    exact FrobHom.prodLin_rot L FL.Z θ _
  have hpm : (QuotMap.polMapH L FL.Z L FL.Z (FrobHom.frobH L j hpr hp)).f (prodLin L FL.Z (orb L j θ (n + 1)))
      = prodLin L FL.Z (orb L j θ (n + 1)) :=
    (SimpleSplit.pm_prodLin L FL.Z L FL.Z (FrobHom.frobH L j hpr hp) _).trans hrot
  have hfixc : ∀ i, (FrobHom.frobH L j hpr hp).f (coef L (prodLin L FL.Z (orb L j θ (n + 1))).1 i)
      = coef L (prodLin L FL.Z (orb L j θ (n + 1))).1 i := fun i => by
    have e1 := SimpleSplit.pm_mk L FL.Z L FL.Z (FrobHom.frobH L j hpr hp) (prodLin L FL.Z (orb L j θ (n + 1))).1
    rw [mk_val, hpm] at e1
    have e2 := congrArg (fun x : PolT L FL.Z => coef L x.1 i) e1
    rw [← FactorRoot.coef_mapH L L (FrobHom.frobH L j hpr hp)]
    exact ((ext_mk L FL.Z _) i).symm.trans e2.symm
  have hc : ∀ i, Exists fun c => coef L (prodLin L FL.Z (orb L j θ (n + 1))).1 i = φ.f c := fun i =>
    FixFp.fix_fp L j φ FL h10 hL hpr _ (hfixc i)
  obtain ⟨l0, hl0⟩ := lift_list L j φ _ hc
  have hg : MonicD L (prodLin L FL.Z (orb L j θ (n + 1))).1 (n + 1) := by
    have hm := prodLin_monic L FL.Z (orb L j θ (n + 1))
    rw [len_orb] at hm
    exact hm
  have hcf : ∀ i, φ.f (coef (ZMod.ring (j + 1)) l0 i) = coef L (prodLin L FL.Z (orb L j θ (n + 1))).1 i := fun i =>
    (FactorRoot.coef_mapH _ L φ l0 i).symm.trans (by rw [hl0])
  refine Exists.intro l0 (And.intro (And.intro ?_ ?_) ?_)
  · exact phi_inj L j φ h10 hpr _ _ (((hcf (n + 1)).trans hg.1).trans φ.one.symm)
  · exact fun i hi => phi_inj L j φ h10 hpr _ _ (((hcf i).trans (hg.2 i hi)).trans φ.zero.symm)
  · rw [hl0]
    exact ev_prod L FL _ θ (mem_orb L j θ n)

/-- **distinct Frobenius iterates**: if no monic polynomial over ℤ/ℓ of degree 1..d vanishes at θ, then
  θ^(ℓ^a) ≠ θ^(ℓ^(a+s+1)) whenever s + 1 + a ≤ d. -/
theorem orbit_ne (FL : FieldT L) (h10 : L.one = L.zero → False) (hL : NoZD L)
    (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (θ : T) (d : Nat)
    (hmin : ∀ (l0 : List (ZMod.Zp (j + 1))) (m : Nat), MonicD (ZMod.ring (j + 1)) l0 m → m ≤ d →
      ev L (l0.map φ.f) θ = L.zero → False)
    (a s : Nat) (hd : s + 1 + a ≤ d) (he : fi L j a θ = fi L j (s + 1 + a) θ) : False := by
  have hp := FrobHom.char_of L j φ
  rw [FrobHom.fi_comp L j (s + 1) θ a] at he
  have hfix := FrobHom.fi_inj L j hpr hp hL _ _ a he
  obtain ⟨l0, hl0, hev⟩ := orbit_gen L j φ FL h10 hL hpr θ s hfix.symm
  exact hmin l0 (s + 1) hl0 (Nat.le_trans (Nat.le_add_right (s + 1) a) hd) hev

end gen

section quot
open AdjRootZ (iota theta)
open PolQuotZ (qRing)

/-- **no low-degree monic polynomial vanishes at θ** in K[y]/(h ++ [1]), deg ≤ |h| − 1. -/
theorem no_low (j : Nat) (h0 : ZMod.Zp (j + 1)) (hs : List (ZMod.Zp (j + 1)))
    (l0 : List (ZMod.Zp (j + 1))) (m : Nat) (hl0 : MonicD (ZMod.ring (j + 1)) l0 m) (hm : m ≤ hs.length)
    (he : ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))
      (l0.map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).f)
      (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))
      = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).zero) : False := by
  rw [AdjRootZ.ev_class] at he
  have hz : mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) l0
      = mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (MonicD.firstN (ZMod.ring (j + 1)) l0 m ++ [(ZMod.ring (j + 1)).one]) :=
    mk_eq _ _ _ _ (MonicD.monic_split _ m l0 hl0)
  have hlen : (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))
      (MonicD.firstN (ZMod.ring (j + 1)) l0 m ++ [(ZMod.ring (j + 1)).one])).1.length ≤ (h0 :: hs).length :=
    Nat.le_trans (PolQuot.len_trim (ZpField.zTest (j + 1)).isZ _) (by
      rw [SepIrr.len_app1, MonicD.len_firstN]
      exact Nat.succ_le_succ hm)
  have h1 := congrArg Subtype.val he
  rw [hz] at h1
  have h2 : PolQuotZ.red (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)
      (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (MonicD.firstN (ZMod.ring (j + 1)) l0 m ++ [(ZMod.ring (j + 1)).one]))
      = PolQuotZ.red (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs) (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).zero := h1
  rw [PolQuotZ.red_short _ _ _ _ hlen, PolQuotZ.red_short _ _ _ _ (Nat.zero_le _)] at h2
  have hmz : MonicD (ZMod.ring (j + 1)) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))
      (MonicD.firstN (ZMod.ring (j + 1)) l0 m ++ [(ZMod.ring (j + 1)).one])).1 m :=
    MonicD.monic_ext _ _ _ m (ext_symm _ _ _ (ext_mk _ _ _)) (MonicD.monic_ext _ _ _ m (MonicD.monic_split _ m l0 hl0) hl0)
  have h3 := hmz.1
  rw [h2] at h3
  exact GaussDesc.red_pnz j (h3.symm.trans
    (show coef (ZMod.ring (j + 1)) (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).zero.1 m = (ZMod.ring (j + 1)).zero from rfl))

/-- **the Frobenius orbit of θ in 𝔽_ℓ[y]/(h) is distinct**: h = h0 :: hs ++ [1] irreducible of degree d + 1
  (d = |hs|), then θ^(ℓ^a) ≠ θ^(ℓ^(s+1+a)) for s + 1 + a ≤ d. -/
theorem orbit_q (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (h0 : ZMod.Zp (j + 1)) (hs : List (ZMod.Zp (j + 1)))
    (hirr : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)))
      (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])))
    (a s : Nat) (hd : s + 1 + a ≤ hs.length)
    (he : fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j a
        (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))
      = fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j (s + 1 + a)
        (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))) : False :=
  orbit_ne (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j
    (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))
    (QuotField.quotField (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (h0 :: hs)
      (SepIrr.irr_res (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (h0 :: hs) hirr))
    (OracleLift.k0_nontriv (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (GaussDesc.red_pnz j) h0 hs)
    (OracleLift.field_nozd _ (QuotField.quotField (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (h0 :: hs)
      (SepIrr.irr_res (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (h0 :: hs) hirr)))
    hpr _ hs.length (fun l0 m hl0 hm hev => no_low j h0 hs l0 m hl0 hm hev) a s hd he

end quot

end FrobOrbit

#print axioms FrobOrbit.one_add
#print axioms FrobOrbit.orb
#print axioms FrobOrbit.orb_map
#print axioms FrobOrbit.fi_inner
#print axioms FrobOrbit.orb_snoc
#print axioms FrobOrbit.mem_orb
#print axioms FrobOrbit.prodLin_monic
#print axioms FrobOrbit.len_orb
#print axioms FrobOrbit.ev_prod
#print axioms FrobOrbit.phi_inj
#print axioms FrobOrbit.lift_list
#print axioms FrobOrbit.orbit_gen
#print axioms FrobOrbit.orbit_ne
#print axioms FrobOrbit.no_low
#print axioms FrobOrbit.orbit_q
