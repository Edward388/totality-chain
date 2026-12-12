/-
  lang/EmbFq — the unramified level of degree d embeds into the level of degree d m (LGL P2d-0, T4, Tr23d-3d:
  the emb field of the unramified tower, modulo ℓ). For h̄ = (h0 :: hs) ++ [1] irreducible of degree d over ℤ/ℓ
  and ḡ = (g0 :: gs) ++ [1] irreducible of degree d m,
      h̄ has a root in F′ = 𝔽_ℓ[y]/(ḡ).                                                           (emb_fq)
  h̄ divides X^(ℓ^(d m)) − X over 𝔽_ℓ (lang/FrobDiv); mapped into F′[x] (lang/QuotMap.polMapH) this is
  ∏_{c ∈ F′} (x − c) (lang/SplitXq with the list of lang/ElemList and Fermat, lang/FpFermat), so h̄ has a root
  in F′ (lang/EmbRoot). The generic form (emb_gen) holds for any ring map into a field.
    pm_mk, map_rep, map2, xq_mk, monic_G, pow2, emb_gen, emb_fq
  Lean 4 core plus lang/EmbRoot and lang/QuotMap; proofs by hand (lib_ring), no axioms.
-/
import lang.EmbRoot
import lang.QuotMap
import lang.ElemList

namespace EmbFq

open DetChain
open LibPoly (ev Dist)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR negR coef_neg)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk)
open ResEuclid (FieldT)
open MonicD (MonicD)
open PolQuotZ (QT qRing Gm)
open AdjRootZ (iota)
open QuotMap (polMapH)

section
variable {S T : Type} (K : CRing S) (Z : ZTest K) (L : CRing T) (ZL : ZTest L) (φ : RHom K L)

theorem pm_mk (p : List S) : (polMapH K Z L ZL φ).f (mk K Z p) = mk L ZL (p.map φ.f) := by
  show mk L ZL ((mk K Z p).1.map φ.f) = mk L ZL (p.map φ.f)
  exact mk_eq L ZL _ _ (FactorRoot.map_ext K L φ _ _ (ext_mk K Z p))

theorem map_rep : ∀ k, (List.replicate k K.zero ++ [K.one]).map φ.f = List.replicate k L.zero ++ [L.one]
  | 0 => congrArg (fun u => [u]) φ.one
  | k + 1 => by
    show φ.f K.zero :: (List.replicate k K.zero ++ [K.one]).map φ.f = L.zero :: (List.replicate k L.zero ++ [L.one])
    rw [φ.zero, map_rep k]

theorem map2 (a b : S) : [a, b].map φ.f = [φ.f a, φ.f b] := rfl

end

section
variable {T : Type} (L : CRing T)

theorem xq_mk (Z : ZTest L) (n : Nat) :
    (polRing L Z).add (mk L Z (List.replicate (n + 1 + 1) L.zero ++ [L.one])) ((polRing L Z).neg (mk L Z [L.zero, L.one]))
      = mk L Z (SplitXq.xq L n) := by
  have hneg : (polRing L Z).neg (mk L Z [L.zero, L.one]) = mk L Z [L.zero, L.neg L.one] := by
    show mk L Z (negR L (mk L Z [L.zero, L.one]).1) = mk L Z [L.zero, L.neg L.one]
    exact mk_eq L Z _ _ (fun i => by
      rw [coef_neg, ext_mk L Z _ i]
      cases i with
      | zero =>
        show L.neg L.zero = L.zero
        lib_ring
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          show L.neg L.zero = L.zero
          lib_ring)
  show _ = mk L Z (addR L (List.replicate (n + 1 + 1) L.zero ++ [L.one]) [L.zero, L.neg L.one])
  rw [HenselDeg.mk_add L Z, hneg]

theorem monic_G : ∀ l : List T, MonicD L (l ++ [L.one]) l.length
  | [] => And.intro rfl (fun i hi => by
      cases i with
      | zero => exact absurd hi (Nat.lt_irrefl _)
      | succ i => rfl)
  | _ :: l => And.intro (monic_G l).1 (fun i hi => by
      cases i with
      | zero => exact absurd hi (Nat.not_lt_zero _)
      | succ i => exact (monic_G l).2 i (Nat.lt_of_succ_lt_succ hi))

end

theorem pow2 (j : Nat) : ∀ k, Exists fun n => (j + 1 + 1) ^ (k + 1) = n + 1 + 1
  | 0 => Exists.intro j (by
      show (j + 1 + 1) ^ 0 * (j + 1 + 1) = j + 1 + 1
      exact Nat.one_mul _)
  | k + 1 =>
    match pow2 j k with
    | ⟨n, hn⟩ => Exists.intro ((n + 1 + 1) * (j + 1) + n)
        ((congrArg (fun x => x * (j + 1 + 1)) hn).trans rfl)

/-- **generic form**: if h ++ [1] divides X^(n+2) − X over K and L is a field with n + 2 distinct elements
    satisfying c^(n+2) = c, then h ++ [1] has a root among them. -/
theorem emb_gen {S T : Type} (K : CRing S) (Z : ZTest K) (L : CRing T) (FL : FieldT L) (h10 : L.one = L.zero → False)
    (hL : NoZD L) (φ : RHom K L) (h0 : S) (hs : List S) (n : Nat) (Q : PolT K Z)
    (hQ : (polRing K Z).add (mk K Z (List.replicate (n + 1 + 1) K.zero ++ [K.one])) ((polRing K Z).neg (mk K Z [K.zero, K.one]))
      = (polRing K Z).mul Q (Gm K Z (h0 :: hs)))
    (Ls : List T) (hlen : Ls.length = n + 1 + 1) (hd : Dist Ls) (hfix : ∀ c, c ∈ Ls → Frobenius.pw L c (n + 1 + 1) = c) :
    Exists fun c => c ∈ Ls ∧ ev L (((h0 :: hs) ++ [K.one]).map φ.f) c = L.zero := by
  have e1 := congrArg (polMapH K Z L FL.Z φ).f hQ
  rw [(polMapH K Z L FL.Z φ).add, (polMapH K Z L FL.Z φ).neg, (polMapH K Z L FL.Z φ).mul, pm_mk, pm_mk,
    QuotMap.pm_G, map_rep, map2, φ.zero, φ.one, xq_mk] at e1
  have hsp := SplitXq.split_all L FL hL (SplitXq.xq L n) (n + 1 + 1) (SplitXq.xq_monic L n) Ls hlen hd (fun c hc => by
    rw [SplitXq.ev_xq, hfix c hc]
    lib_ring)
  have hm := monic_G L ((h0 :: hs).map φ.f)
  rw [FixFp.len_map] at hm
  obtain ⟨c, hc, e⟩ := EmbRoot.root_of_dvd L FL h10 ((h0 :: hs).map φ.f ++ [L.one]) hs.length hm Ls
    ((polMapH K Z L FL.Z φ).f Q) (hsp.symm.trans e1)
  refine Exists.intro c (And.intro hc ?_)
  rw [QuotMap.map_G K L φ]
  exact e

/-- **h̄ of degree d has a root in 𝔽_ℓ[y]/(ḡ) for ḡ irreducible of degree d m.** -/
theorem emb_fq (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h0 : ZMod.Zp (j + 1))
    (hs : List (ZMod.Zp (j + 1)))
    (hirr : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one])))
    (g0 : ZMod.Zp (j + 1)) (gs : List (ZMod.Zp (j + 1)))
    (hirr' : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((g0 :: gs) ++ [(ZMod.ring (j + 1)).one])))
    (m : Nat) (hdeg : gs.length + 1 = (hs.length + 1) * m) :
    Exists fun c : QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (g0 :: gs) =>
      ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (g0 :: gs))
        (((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (g0 :: gs)).f) c
        = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (g0 :: gs)).zero := by
  have FQ : FieldT (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (g0 :: gs)) :=
    QuotField.quotField (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (g0 :: gs)
      (SepIrr.irr_res (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (g0 :: gs) hirr')
  have h10 : (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (g0 :: gs)).one = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (g0 :: gs)).zero → False :=
    OracleLift.k0_nontriv (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (GaussDesc.red_pnz j) g0 gs
  have hL : NoZD (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (g0 :: gs)) := OracleLift.field_nozd _ FQ
  obtain ⟨n, hn⟩ := pow2 j gs.length
  obtain ⟨Ls, hlen, hd, _⟩ := ElemList.all_elems_Zp j (g0 :: gs)
  obtain ⟨Q, hQ⟩ := FrobDiv.frob_div j hpr h0 hs hirr m
  rw [← hdeg, hn] at hQ
  obtain ⟨c, _, e⟩ := emb_gen (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (g0 :: gs))
    FQ h10 hL (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (g0 :: gs)) h0 hs n Q hQ Ls (hlen.trans hn) hd
    (fun c _ => by
      have hf := FpFermat.fermat j hpr g0 gs hirr' c
      rw [FrobDiv.fi_pw, hn] at hf
      exact hf)
  exact Exists.intro c e

end EmbFq

#print axioms EmbFq.pm_mk
#print axioms EmbFq.map_rep
#print axioms EmbFq.map2
#print axioms EmbFq.xq_mk
#print axioms EmbFq.monic_G
#print axioms EmbFq.pow2
#print axioms EmbFq.emb_gen
#print axioms EmbFq.emb_fq
