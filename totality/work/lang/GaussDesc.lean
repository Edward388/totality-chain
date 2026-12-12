/-
  lang/GaussDesc — Gauss's lemma for monic polynomials (LGL P2d-0, T4, Tr20a). If g, h ∈ ℚ[x] are monic and g h
  has integer coefficients, then g has integer coefficients. With IntL a g G: a g = G for an integer list G,
      IntL a g G,  IntL b h H,  g h = f  ⇒  ∃ G₀, IntL 1 g G₀.                                    (gauss_desc)
  Descent on a b: for a prime p ∣ a (a ≥ 2), G H = a b f reduces to 0 mod p, so G or H reduces to 0 in 𝔽_p[x]
  (lang/PolNoZD on lang/ZpField); then p divides the top coefficient a (resp. b) and G/p (resp. H/p) is integral,
  which lowers a b.
    IntL, cast_inj_list, top_coef, cancelQ, castQ_p_ne, prod_rel, red_prod, red_pnz, div_top, div_intL, meas,
    gauss_desc
  Lean 4 core plus lang/IntRed, lang/PolNoZD, lang/ZpField and lang/KronDivZ; proofs by hand (lib_ring, lib_nat),
  no axioms.
-/
import lang.IntRed
import lang.PolNoZD
import lang.ZpField
import lang.KronDivZ

namespace GaussDesc

open DetChain LibRing
open LibInt (intR)
open LibRat (Q ratR)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (scal mulR coef_scal mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open HenselDeg (mk_mul mk_scal mk_cmul ext_of_mk)
open KronCast (castQ castQ_inj castQ_mul castQ_zero)
open KronDivZ (castH)
open RatFieldT (ratFT)
open MonicD (MonicD)
open FactorRoot (coef_mapH map_mulR map_ext)

/-- a g = G with G an integer list. -/
def IntL (a : Nat) (g : List Q) (G : List Int) : Prop :=
  Ext ratR (G.map castH.f) (scal ratR (castQ (Int.ofNat a)) g)

theorem cast_inj_list (G H : List Int) (h : Ext ratR (G.map castH.f) (H.map castH.f)) : Ext intR G H := fun i =>
  castQ_inj _ _ ((coef_mapH intR ratR castH G i).symm.trans ((h i).trans (coef_mapH intR ratR castH H i)))

/-- **the top coefficient of G is a.** -/
theorem top_coef (a : Nat) (g : List Q) (G : List Int) (e : Nat) (hG : IntL a g G) (hg : MonicD ratR g e) :
    coef intR G e = Int.ofNat a := by
  apply castQ_inj
  have h1 := hG e
  rw [coef_mapH intR ratR castH G e, coef_scal, hg.1] at h1
  show castH.f (coef intR G e) = castQ (Int.ofNat a)
  rw [h1]
  lib_ring

/-- cancellation by a nonzero rational. -/
theorem cancelQ (c x y : Q) (hc : c = ratR.zero → False) (h : ratR.mul c x = ratR.mul c y) : x = y := by
  have e : ratR.mul c (ratR.add x (ratR.neg y)) = ratR.zero := by
    have e2 : ratR.mul c (ratR.add x (ratR.neg y)) = ratR.add (ratR.mul c x) (ratR.neg (ratR.mul c y)) := by
      lib_ring
    rw [e2, h]
    lib_ring
  cases LibRat.rat_noZD _ _ e with
  | inl h0 => exact (hc h0).elim
  | inr h0 =>
    have e3 : x = ratR.add (ratR.add x (ratR.neg y)) y := by lib_ring
    rw [e3, h0]
    lib_ring

theorem castQ_p_ne (m : Nat) : castQ (Int.ofNat (m + 1)) = ratR.zero → False := fun h =>
  Int.noConfusion (castQ_inj _ _ (h.trans castQ_zero.symm)) (fun h' => Nat.noConfusion h')

/-- **G H = a b f over the integers.** -/
theorem prod_rel (a b : Nat) (g h : List Q) (G H f : List Int) (hG : IntL a g G) (hH : IntL b h H)
    (hf : Ext ratR (mulR ratR g h) (f.map castH.f)) :
    Ext intR (mulR intR G H) (scal intR (Int.ofNat (a * b)) f) := by
  apply cast_inj_list
  have e1 : mk ratR ratFT.Z (mulR ratR (G.map castH.f) (H.map castH.f))
      = mk ratR ratFT.Z (scal ratR (castQ (Int.ofNat (a * b))) (f.map castH.f)) := by
    rw [mk_mul, mk_eq ratR ratFT.Z _ _ hG, mk_eq ratR ratFT.Z _ _ hH, mk_scal, mk_scal, mk_scal,
      ← mk_eq ratR ratFT.Z _ _ hf, mk_mul]
    have e : castQ (Int.ofNat (a * b)) = ratR.mul (castQ (Int.ofNat a)) (castQ (Int.ofNat b)) :=
      castQ_mul (Int.ofNat a) (Int.ofNat b)
    rw [e, mk_cmul]
    lib_ring
  have e2 : Ext ratR ((scal intR (Int.ofNat (a * b)) f).map castH.f)
      (scal ratR (castQ (Int.ofNat (a * b))) (f.map castH.f)) := fun i => by
    rw [coef_mapH intR ratR castH, coef_scal, coef_scal, coef_mapH intR ratR castH]
    exact castQ_mul _ _
  exact ext_trans ratR _ _ _ (map_mulR intR ratR castH H G)
    (ext_trans ratR _ _ _ (ext_of_mk ratR ratFT.Z _ _ e1) (ext_symm ratR _ _ e2))

/-- **G H ≡ 0 mod p when p ∣ a.** -/
theorem red_prod (m k b : Nat) (G H f : List Int)
    (hr : Ext intR (mulR intR G H) (scal intR (Int.ofNat (k * (m + 1) * b)) f)) :
    (polRing (ZMod.ring m) (ZpField.zTest m)).mul (mk (ZMod.ring m) (ZpField.zTest m) (G.map (IntRed.rho m).f))
      (mk (ZMod.ring m) (ZpField.zTest m) (H.map (IntRed.rho m).f)) = (polRing (ZMod.ring m) (ZpField.zTest m)).zero := by
  rw [← mk_mul]
  have e : Ext (ZMod.ring m) (mulR (ZMod.ring m) (G.map (IntRed.rho m).f) (H.map (IntRed.rho m).f)) [] := fun i => by
    rw [← map_mulR intR (ZMod.ring m) (IntRed.rho m) H G i, map_ext intR _ (IntRed.rho m) _ _ hr i,
      coef_mapH intR _ (IntRed.rho m), coef_scal]
    have e1 : Int.mul (Int.ofNat (k * (m + 1) * b)) (coef intR f i)
        = Int.ofNat (m + 1) * (Int.ofNat (k * b) * coef intR f i) := by
      show Int.ofNat (k * (m + 1) * b) * coef intR f i = _
      have e2 : k * (m + 1) * b = (m + 1) * (k * b) := by lib_nat
      rw [e2]
      show Int.ofNat (m + 1) * Int.ofNat (k * b) * coef intR f i = _
      lib_int
    show castZ (ZMod.ring m) (Int.mul (Int.ofNat (k * (m + 1) * b)) (coef intR f i)) = _
    rw [e1]
    exact IntRed.red_mul m _
  exact (mk_eq _ _ _ _ e).trans (mk_val _ _ (polRing (ZMod.ring m) (ZpField.zTest m)).zero)

theorem red_pnz (l : Nat) : (ZMod.ring (l + 1)).one = (ZMod.ring (l + 1)).zero → False := fun h => by
  have h2 : ZMod.md (l + 1) 1 = ZMod.md (l + 1) 0 := congrArg Subtype.val h
  rw [ZMod.md_small (l + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ l))] at h2
  have h3 : (1 : Nat) = 0 := h2
  exact Nat.noConfusion h3

/-- **G ≡ 0 mod p ⇒ G = p G′ and p divides the top coefficient.** -/
theorem div_top (m a : Nat) (g : List Q) (G : List Int) (e : Nat) (hG : IntL a g G) (hg : MonicD ratR g e)
    (h0 : mk (ZMod.ring m) (ZpField.zTest m) (G.map (IntRed.rho m).f) = (polRing (ZMod.ring m) (ZpField.zTest m)).zero) :
    Exists fun G' : List Int => Ext intR G (scal intR (Int.ofNat (m + 1)) G') ∧ FTAChain.Dv (m + 1) a := by
  have hz : Ext (ZMod.ring m) (G.map (IntRed.rho m).f) [] := ext_of_mk _ (ZpField.zTest m) _ [] h0
  obtain ⟨G', hG'⟩ := IntRed.red_list m G (fun i => (coef_mapH intR _ (IntRed.rho m) G i).symm.trans (hz i))
  refine ⟨G', hG', ?_⟩
  have ht := top_coef a g G e hG hg
  rw [hG' e, coef_scal] at ht
  apply ZMod.md_zero_dv
  have e1 : castZ (ZMod.ring m) (Int.ofNat a) = (ZMod.ring m).zero := by
    rw [← ht]
    exact IntRed.red_mul m _
  have e2 : ZMod.mk m a = ZMod.mk m 0 := (IntCast.castN_mk m a).symm.trans e1
  exact congrArg Subtype.val e2

/-- **from G = p G′ and a = k p: k g = G′.** -/
theorem div_intL (m k : Nat) (g : List Q) (G G' : List Int) (hG : IntL (k * (m + 1)) g G)
    (hG' : Ext intR G (scal intR (Int.ofNat (m + 1)) G')) : IntL k g G' := fun i => by
  apply cancelQ (castQ (Int.ofNat (m + 1))) _ _ (castQ_p_ne m)
  have h1 := hG i
  rw [coef_mapH intR ratR castH G i, hG' i, coef_scal, coef_scal] at h1
  rw [coef_mapH intR ratR castH G' i, coef_scal]
  have e : castQ (Int.ofNat (k * (m + 1))) = ratR.mul (castQ (Int.ofNat k)) (castQ (Int.ofNat (m + 1))) :=
    castQ_mul (Int.ofNat k) (Int.ofNat (m + 1))
  have e2 : castH.f (intR.mul (Int.ofNat (m + 1)) (coef intR G' i))
      = ratR.mul (castQ (Int.ofNat (m + 1))) (castQ (coef intR G' i)) := castQ_mul _ _
  rw [e2, e] at h1
  show ratR.mul (castQ (Int.ofNat (m + 1))) (castQ (coef intR G' i)) = _
  rw [h1]
  lib_ring

theorem meas (X l N : Nat) (hX : 1 ≤ X) (h : X * (l + 2) ≤ N + 1) : X ≤ N := by
  have e : X * (l + 2) = X + X + X * l := by lib_nat
  rw [e] at h
  exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hX X)
    (Nat.le_trans (Nat.le_add_right (X + X) (X * l)) h))

theorem one_le_mul (a b : Nat) : 1 ≤ (a + 1) * (b + 1) := by
  have e : (a + 1) * (b + 1) = a * (b + 1) + b + 1 := by lib_nat
  rw [e]
  exact Nat.succ_le_succ (Nat.zero_le _)

/-- **Gauss's lemma for monic polynomials (descent form).** -/
theorem gauss_desc (g h : List Q) (f : List Int) (e1 e2 : Nat) (hg : MonicD ratR g e1) (hh : MonicD ratR h e2)
    (hf : Ext ratR (mulR ratR g h) (f.map castH.f)) :
    ∀ (N a1 b1 : Nat) (G H : List Int), (a1 + 1) * (b1 + 1) ≤ N → IntL (a1 + 1) g G → IntL (b1 + 1) h H →
      Exists fun G0 : List Int => IntL 1 g G0
  | 0, a1, b1, _, _, hN, _, _ => absurd (Nat.le_trans (one_le_mul a1 b1) hN) (Nat.not_succ_le_zero 0)
  | _ + 1, 0, _, G, _, _, hG, _ => ⟨G, hG⟩
  | N + 1, c + 1, b1, G, H, hN, hG, hH => by
    obtain ⟨l, hl, hmin⟩ := FTAChain.lp_exists c
    have hpr := FTAChain.lp_prime (c + 1 + 1) l hl hmin
    obtain ⟨k, hk⟩ := hl
    cases k with
    | zero =>
      have e : c + 1 + 1 = 0 := hk.trans (FTAChain.nzero_mul _)
      exact Nat.noConfusion e
    | succ k1 =>
      have hr := prod_rel (c + 1 + 1) (b1 + 1) g h G H f hG hH hf
      rw [hk] at hr hG hN
      have hnz := PolNoZD.pol_nozd (ZMod.ring (l + 1)) (ZpField.zpField l hpr) (red_pnz l) _ _
        (red_prod (l + 1) (k1 + 1) (b1 + 1) G H f hr)
      cases hnz with
      | inl h0 =>
        obtain ⟨G', hG', _⟩ := div_top (l + 1) _ g G e1 hG hg h0
        have hN' : (k1 + 1) * (b1 + 1) ≤ N := by
          apply meas _ l N (one_le_mul k1 b1)
          have e : (k1 + 1) * (b1 + 1) * (l + 2) = (k1 + 1) * (l + 1 + 1) * (b1 + 1) := by lib_nat
          rw [e]
          exact hN
        exact gauss_desc g h f e1 e2 hg hh hf N k1 b1 G' H hN' (div_intL (l + 1) (k1 + 1) g G G' hG hG') hH
      | inr h0 =>
        obtain ⟨H', hH', hdb⟩ := div_top (l + 1) _ h H e2 hH hh h0
        obtain ⟨kb, hkb⟩ := hdb
        cases kb with
        | zero =>
          have e : b1 + 1 = 0 := hkb.trans (FTAChain.nzero_mul _)
          exact Nat.noConfusion e
        | succ kb1 =>
          rw [hkb] at hH hN
          have hN' : (k1 + 1) * (l + 1 + 1) * (kb1 + 1) ≤ N := by
            apply meas _ l N (by
              have e : (k1 + 1) * (l + 1 + 1) * (kb1 + 1) = (k1 * (l + 1 + 1) + l + 1) * (kb1 + 1) + kb1 + 1 := by
                lib_nat
              rw [e]
              exact Nat.succ_le_succ (Nat.zero_le _))
            have e : (k1 + 1) * (l + 1 + 1) * (kb1 + 1) * (l + 2)
                = (k1 + 1) * (l + 1 + 1) * ((kb1 + 1) * (l + 1 + 1)) := by
              lib_nat
            rw [e]
            exact hN
          have e3 : (k1 + 1) * (l + 1 + 1) = (k1 * (l + 1 + 1) + l + 1) + 1 := by lib_nat
          rw [e3] at hG hN'
          exact gauss_desc g h f e1 e2 hg hh hf N _ kb1 G H' hN' hG (div_intL (l + 1) (kb1 + 1) h H H' hH hH')

end GaussDesc

#print axioms GaussDesc.IntL
#print axioms GaussDesc.cast_inj_list
#print axioms GaussDesc.top_coef
#print axioms GaussDesc.cancelQ
#print axioms GaussDesc.castQ_p_ne
#print axioms GaussDesc.prod_rel
#print axioms GaussDesc.red_prod
#print axioms GaussDesc.red_pnz
#print axioms GaussDesc.div_top
#print axioms GaussDesc.div_intL
#print axioms GaussDesc.meas
#print axioms GaussDesc.one_le_mul
#print axioms GaussDesc.gauss_desc
