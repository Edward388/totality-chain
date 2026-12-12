/-
  lang/UnramTower — the unramified tower of ℚ_ℓ as computed data (LGL P2d-0, T4, Tr23e-5d). For a prime ℓ = j + 2
  the levels h_m (m ≥ 0) are the lifts of the first irreducible monic polynomial of degree 2^(m+1) over 𝔽_ℓ in the
  list of all candidates (lang/IrrFind.pick; one exists by lang/IrrPow2), and the embeddings j m are the computed
  root sequences of h_m in ℤ_ℓ[y]/(h_(m+1)) (lang/EmbPick). Everything is a function of m, without choice:
      UTower ℓ   levels h, CoefIrr, embeddings j with RootSeq ℓ (h m) (h (m+1)) (j m), and every level Galois
                 (deg h_m distinct root sequences of h_m), i.e. AlgClos.Tower without the field closed;
      utower j hpr : UTower (j + 2).                                                                    (utower)
  The ramified layers (needed for closed) come later.
    UTower, cons_of_len, pred_pow, tb, tb_spec, lvl, embL, lvl_irr, lvl_gal, lvl_emb, utower
  Lean 4 core plus lang/IrrFind, lang/IrrPow2, lang/EmbPick, lang/UnramLevel; proofs by hand, no axioms.
-/
import lang.IrrFind
import lang.IrrPow2
import lang.EmbPick
import lang.UnramLevel

namespace UnramTower

open DetChain
open Found.Mot60 (mk polRing)
open NumField (ZP degZ)
open GalRepW (CoefIrr)
open AlgClos (RootSeq DistinctSeq)

/-- the unramified tower: AlgClos.Tower without closed. -/
structure UTower (ℓ : Nat) where
  h : Nat → ZP
  irr : ∀ m, CoefIrr ℓ (h m)
  j : Nat → Nat → ZP
  emb : ∀ m, RootSeq ℓ (h m) (h (m + 1)) (j m)
  galois : ∀ m, Exists fun rs : List (Nat → ZP) => rs.length = degZ (h m) ∧
    (∀ r, r ∈ rs → RootSeq ℓ (h m) (h m) r) ∧
    ∀ a b : Nat, ∀ ha : a < rs.length, ∀ hb : b < rs.length, a ≠ b →
      DistinctSeq ℓ (h m) (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩)

theorem cons_of_len {α : Type} (n : Nat) : ∀ t : List α, t.length = n + 1 → Exists fun a => Exists fun s => t = a :: s
  | [], h => Nat.noConfusion h
  | a :: s, _ => ⟨a, s, rfl⟩

theorem pred_pow (m : Nat) : Nat.pred (2 ^ (m + 1)) + 1 = 2 ^ (m + 1) := by
  obtain ⟨k, hk⟩ := IrrPow2.pow2_pos (m + 1)
  rw [hk]
  rfl

section
variable (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)

/-- the computed irreducible of degree 2^(m+1) over 𝔽_ℓ (without its leading 1). -/
def tb (m : Nat) : List (ZMod.Zp (j + 1)) :=
  IrrFind.pick (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (FinFac.allZp (j + 1)) (Nat.pred (2 ^ (m + 1)))
    (FinFac.allL (FinFac.allZp (j + 1)) (Nat.pred (2 ^ (m + 1)) + 1))

theorem tb_spec (m : Nat) : (tb j hpr m).length = 2 ^ (m + 1) ∧
    LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (tb j hpr m ++ [(ZMod.ring (j + 1)).one])) := by
  obtain ⟨h0, hs, hirr, hl⟩ := IrrPow2.irr_pow2 j hpr m
  have e := IrrFind.find_irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (GaussDesc.red_pnz j) (FinFac.allZp (j + 1))
    (FinFac.mem_allZp (j + 1)) (Nat.pred (2 ^ (m + 1))) (h0 :: hs) (hl.trans (pred_pow m).symm) hirr
  exact And.intro (e.1.trans (pred_pow m)) e.2

/-- the level h_m. -/
def lvl (m : Nat) : ZP := HenselRed.liftL (j + 1) (tb j hpr m ++ [(ZMod.ring (j + 1)).one])

/-- the embedding K_m → K_(m+1). -/
def embL (m : Nat) : Nat → ZP := EmbPick.embJ j (tb j hpr (m + 1)) (tb j hpr m ++ [(ZMod.ring (j + 1)).one])

theorem lvl_irr (m : Nat) : CoefIrr (j + 1 + 1) (lvl j hpr m) := by
  obtain ⟨hl, hirr⟩ := tb_spec j hpr m
  obtain ⟨h0, hs, e⟩ := cons_of_len _ (tb j hpr m) (hl.trans (pred_pow m).symm)
  rw [e] at hirr
  show CoefIrr (j + 1 + 1) (HenselRed.liftL (j + 1) (tb j hpr m ++ [(ZMod.ring (j + 1)).one]))
  rw [e]
  have hm := GaussIrr.zp_monic _ _ (UnramLayer.monic_lift j _ _ (SepIrr.monicG (ZMod.ring (j + 1)) h0 hs))
  apply CoefIrrRed.coefIrr_red j _ hm.1
  · rw [hm.2]
    exact Nat.succ_le_succ (Nat.zero_le _)
  · rw [HenselRed.lift_map]
    exact hirr

theorem lvl_gal (m : Nat) : Exists fun rs : List (Nat → ZP) => rs.length = degZ (lvl j hpr m) ∧
    (∀ r, r ∈ rs → RootSeq (j + 1 + 1) (lvl j hpr m) (lvl j hpr m) r) ∧
    ∀ a b : Nat, ∀ ha : a < rs.length, ∀ hb : b < rs.length, a ≠ b →
      DistinctSeq (j + 1 + 1) (lvl j hpr m) (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩) := by
  obtain ⟨hl, hirr⟩ := tb_spec j hpr m
  obtain ⟨h0, hs, e⟩ := cons_of_len _ (tb j hpr m) (hl.trans (pred_pow m).symm)
  rw [e] at hirr
  show Exists fun rs : List (Nat → ZP) => rs.length = degZ (HenselRed.liftL (j + 1) (tb j hpr m ++ [(ZMod.ring (j + 1)).one])) ∧
    (∀ r, r ∈ rs → RootSeq (j + 1 + 1) (HenselRed.liftL (j + 1) (tb j hpr m ++ [(ZMod.ring (j + 1)).one])) (HenselRed.liftL (j + 1) (tb j hpr m ++ [(ZMod.ring (j + 1)).one])) r) ∧
    ∀ a b : Nat, ∀ ha : a < rs.length, ∀ hb : b < rs.length, a ≠ b →
      DistinctSeq (j + 1 + 1) (HenselRed.liftL (j + 1) (tb j hpr m ++ [(ZMod.ring (j + 1)).one])) (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩)
  rw [e]
  obtain ⟨A, C, hA⟩ := EmbSep.sep_irr j hpr h0 hs hirr
  exact UnramGal.unram_gal j hpr h0 hs hirr A C hA

theorem lvl_emb (m : Nat) : RootSeq (j + 1 + 1) (lvl j hpr m) (lvl j hpr (m + 1)) (embL j hpr m) := by
  obtain ⟨hl, hirr⟩ := tb_spec j hpr m
  obtain ⟨h0, hs, e⟩ := cons_of_len _ (tb j hpr m) (hl.trans (pred_pow m).symm)
  obtain ⟨hl', hirr'⟩ := tb_spec j hpr (m + 1)
  obtain ⟨g0, gs, e'⟩ := cons_of_len _ (tb j hpr (m + 1)) (hl'.trans (pred_pow (m + 1)).symm)
  rw [e] at hirr hl
  rw [e'] at hirr' hl'
  show RootSeq (j + 1 + 1) (HenselRed.liftL (j + 1) (tb j hpr m ++ [(ZMod.ring (j + 1)).one]))
    (HenselRed.liftL (j + 1) (tb j hpr (m + 1) ++ [(ZMod.ring (j + 1)).one]))
    (EmbPick.embJ j (tb j hpr (m + 1)) (tb j hpr m ++ [(ZMod.ring (j + 1)).one]))
  rw [e, e']
  have hdeg : gs.length + 1 = (hs.length + 1) * 2 := by
    have h1 : gs.length + 1 = 2 ^ (m + 1) * 2 := hl'
    rw [h1]
    have h2 : hs.length + 1 = 2 ^ (m + 1) := hl
    rw [h2]
  exact EmbPick.emb_explicit j hpr h0 hs hirr g0 gs hirr' 2 hdeg

/-- **the unramified tower of ℚ_ℓ, computed.** -/
def utower : UTower (j + 1 + 1) where
  h := lvl j hpr
  irr := lvl_irr j hpr
  j := embL j hpr
  emb := lvl_emb j hpr
  galois := lvl_gal j hpr

end

end UnramTower

#print axioms UnramTower.UTower
#print axioms UnramTower.cons_of_len
#print axioms UnramTower.pred_pow
#print axioms UnramTower.tb
#print axioms UnramTower.tb_spec
#print axioms UnramTower.lvl
#print axioms UnramTower.embL
#print axioms UnramTower.lvl_irr
#print axioms UnramTower.lvl_gal
#print axioms UnramTower.lvl_emb
#print axioms UnramTower.utower
