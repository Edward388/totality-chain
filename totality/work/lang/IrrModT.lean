/-
  lang/IrrModT — irreducibility modulo a composite modulus M = j + 2 by a finite search (LGL P2d-0, T4, Tr23f-3g,
  K5c: the level condition CoefIrr ℓ h with M = ℓ^(N+1), N = 2δ). For a monic integer h of degree e + 1 and its
  reduction h̄ ∈ (ℤ/M)[x], the test
      irrT j h e = true  iff no monic candidate g ++ [1] of degree 1, …, e over ℤ/M divides h̄
  (remainder test lang/MonicTest over the list of all residues FinFac.allZp; candidates FinFac.cands) implies
  NumField.IrrMod M h (irrMod_of): a factorization a b ≡ h (mod M) into monic factors of positive degrees reduces to
  h̄ = ā b̄ with ā monic of degree k + 1 ≤ e (degrees add, 1 ≠ 0 in ℤ/M), so ā = g ++ [1] is a candidate dividing h̄
  (MonicTest.tstR_complete, no field needed). Conversely a failed test yields a monic factor modulo M
  (fac_of_not, MonicTest.tstR_sound), and for M = ℓ^(N+1) a passed test gives GalRepW.CoefIrr ℓ h (coefIrr_of).
    anyT, anyT_true, irrT, deg_unique, irrMod_of, anyT_sound, fac_of_not, coefIrr_of
  Lean 4 core plus lang/CoefIrrRed, lang/MonicTest, lang/CompMonic; proofs by hand, no axioms.
-/
import lang.CoefIrrRed
import lang.MonicTest
import lang.CompMonic

namespace IrrModT

open DetChain
open LibInt (intR)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (mulR mul_congr_l mul_congr_r)
open Found.Mot60 (PolT mk polRing mk_eq ext_mk)
open HenselDeg (mk_mul ext_of_mk)
open NumField (ZP Monic degZ mulZ PEqMod IrrMod)
open MonicD (MonicD)

/-- some candidate passes the test. -/
def anyT {R : Type} (K : CRing R) (Z : Found.Mot60.ZTest K) (l : List R) : List (List R) → Bool
  | [] => false
  | g :: C => MonicTest.tstR K Z g l || anyT K Z l C

theorem or_true_l : ∀ a b : Bool, a = true → (a || b) = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem or_true_r : ∀ a b : Bool, b = true → (a || b) = true
  | true, _, _ => rfl
  | false, _, h => h

theorem anyT_true {R : Type} (K : CRing R) (Z : Found.Mot60.ZTest K) (l g : List R) (hg : MonicTest.tstR K Z g l = true) :
    ∀ C : List (List R), g ∈ C → anyT K Z l C = true
  | [], h => (IrrProd.nil_false g h).elim
  | g' :: C, h => by
    cases h with
    | head => exact or_true_l _ _ hg
    | tail _ h' => exact or_true_r _ _ (anyT_true K Z l g hg C h')

/-- **the test**: no monic candidate of degree 1, …, e divides h̄ modulo j + 2. -/
def irrT (j : Nat) (h : ZP) (e : Nat) : Bool :=
  !(anyT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h.map (IntRed.rho (j + 1)).f)
    (FinFac.cands (FinFac.allZp (j + 1)) e))

/-- the degree of a MonicD polynomial is unique when 1 ≠ 0. -/
theorem deg_unique {R : Type} (K : CRing R) (h10 : K.one = K.zero → False) (p : List R) (d1 d2 : Nat)
    (h1 : MonicD K p d1) (h2 : MonicD K p d2) : d1 = d2 := by
  cases Nat.lt_or_ge d1 d2 with
  | inl hlt => exact (h10 (h2.1.symm.trans (h1.2 d2 hlt))).elim
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl he => exact he.symm
    | inr hlt => exact (h10 (h1.1.symm.trans (h2.2 d1 hlt))).elim

/-- **the finite test proves irreducibility modulo j + 2.** -/
theorem irrMod_of (j : Nat) (h : ZP) (e : Nat) (hm : Monic h) (hd : degZ h = e + 1) (ht : irrT j h e = true) :
    IrrMod (j + 1 + 1) h := by
  refine ⟨hm, by rw [hd]; exact Nat.le_add_left 1 e, fun a b ha hb hpe => ?_⟩
  cases hda : degZ a with
  | zero => exact Or.inl rfl
  | succ k =>
    cases hdb : degZ b with
    | zero => exact Or.inr rfl
    | succ k' =>
      exfalso
      have hma := ZIrrFac.monicD_of a ha
      have hmb := ZIrrFac.monicD_of b hb
      have hmh := ZIrrFac.monicD_of h hm
      rw [hda] at hma
      rw [hdb] at hmb
      rw [hd] at hmh
      have ma := CompMonic.map_monic intR _ (IntRed.rho (j + 1)) a (k + 1) hma
      have mb := CompMonic.map_monic intR _ (IntRed.rho (j + 1)) b (k' + 1) hmb
      have mh := CompMonic.map_monic intR _ (IntRed.rho (j + 1)) h (e + 1) hmh
      have hfac := CoefIrrRed.red_fac j a b h hpe
      rw [← mk_mul] at hfac
      have hext := ext_of_mk _ _ _ _ hfac
      have mab := MonicD.mul_monic (ZMod.ring (j + 1)) _ (k' + 1) mb (k + 1) _ ma
      have e1 := deg_unique (ZMod.ring (j + 1)) (GaussDesc.red_pnz j) _ _ _ mh
        (MonicD.monic_ext _ _ _ _ (ext_symm _ _ _ hext) mab)
      have e2 : e = k + 1 + k' := Nat.succ.inj e1
      have hk : k + 1 ≤ e := by rw [e2]; exact Nat.le_add_right (k + 1) k'
      have hsp := MonicD.monic_split (ZMod.ring (j + 1)) (k + 1) _ ma
      have hcomm : Ext (ZMod.ring (j + 1)) (h.map (IntRed.rho (j + 1)).f)
          (mulR (ZMod.ring (j + 1)) (b.map (IntRed.rho (j + 1)).f)
            (MonicD.firstN (ZMod.ring (j + 1)) (a.map (IntRed.rho (j + 1)).f) (k + 1) ++ [(ZMod.ring (j + 1)).one])) := by
        have c1 : Ext (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) (a.map (IntRed.rho (j + 1)).f) (b.map (IntRed.rho (j + 1)).f))
            (mulR (ZMod.ring (j + 1)) (b.map (IntRed.rho (j + 1)).f) (a.map (IntRed.rho (j + 1)).f)) := by
          apply ext_of_mk _ (ZpField.zTest (j + 1))
          rw [mk_mul, mk_mul]
          exact (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))).mul_comm _ _
        exact ext_trans _ _ _ _ hext (ext_trans _ _ _ _ c1 (mul_congr_r _ _ _ hsp _))
      have ht2 := MonicTest.tstR_complete (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) _ _ _ hcomm
      have hmem := FinFac.mem_cands (FinFac.allZp (j + 1)) (FinFac.mem_allZp (j + 1)) e k
        (MonicD.firstN (ZMod.ring (j + 1)) (a.map (IntRed.rho (j + 1)).f) (k + 1))
        (MonicD.len_firstN (ZMod.ring (j + 1)) (k + 1) (a.map (IntRed.rho (j + 1)).f)) hk
      have hany := anyT_true _ _ _ _ ht2 _ hmem
      have ht' : (!(anyT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h.map (IntRed.rho (j + 1)).f)
          (FinFac.cands (FinFac.allZp (j + 1)) e))) = true := ht
      rw [hany] at ht'
      exact Bool.noConfusion (show false = true from ht')

theorem or_cases : ∀ a b : Bool, (a || b) = true → a = true ∨ b = true
  | true, _, _ => Or.inl rfl
  | false, _, h => Or.inr h

/-- a passing candidate can be read off when the test fails. -/
theorem anyT_sound {R : Type} (K : CRing R) (Z : Found.Mot60.ZTest K) (l : List R) :
    ∀ C : List (List R), anyT K Z l C = true → Exists fun g => g ∈ C ∧ MonicTest.tstR K Z g l = true
  | [], h => Bool.noConfusion h
  | g :: C, h => by
    cases or_cases _ _ h with
    | inl h1 => exact ⟨g, List.Mem.head C, h1⟩
    | inr h2 =>
      obtain ⟨g', hm, ht⟩ := anyT_sound K Z l C h2
      exact ⟨g', List.Mem.tail g hm, ht⟩

/-- **the other side of the test**: if it fails, h̄ = B (g ++ [1]) modulo j + 2 for a monic candidate of degree
  k + 1 ≤ e. -/
theorem fac_of_not (j : Nat) (h : ZP) (e : Nat) (ht : irrT j h e = false) :
    Exists fun g : List (ZMod.Zp (j + 1)) => Exists fun k : Nat => g.length = k + 1 ∧ k + 1 ≤ e ∧
      Ext (ZMod.ring (j + 1)) (h.map (IntRed.rho (j + 1)).f)
        (mulR (ZMod.ring (j + 1))
          (MonicDiv.divM (ZMod.ring (j + 1)) g (h.map (IntRed.rho (j + 1)).f)).1 (g ++ [(ZMod.ring (j + 1)).one])) := by
  have ha : anyT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h.map (IntRed.rho (j + 1)).f)
      (FinFac.cands (FinFac.allZp (j + 1)) e) = true := by
    cases hc : anyT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h.map (IntRed.rho (j + 1)).f)
        (FinFac.cands (FinFac.allZp (j + 1)) e) with
    | true => rfl
    | false =>
      have ht' : (!(anyT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h.map (IntRed.rho (j + 1)).f)
          (FinFac.cands (FinFac.allZp (j + 1)) e))) = false := ht
      rw [hc] at ht'
      exact Bool.noConfusion ht'
  obtain ⟨g, hm, hg⟩ := anyT_sound _ _ _ _ ha
  obtain ⟨k, hk, hke⟩ := FinFac.len_cands _ e g hm
  exact ⟨g, k, hk, hke, MonicTest.tstR_sound (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) g _ hg⟩

/-- **the level condition from the test**: modulus j + 2 = ℓ^(N+1). -/
theorem coefIrr_of (ℓ N j : Nat) (hM : ℓ ^ (N + 1) = j + 1 + 1) (h : ZP) (e : Nat) (hm : Monic h)
    (hd : degZ h = e + 1) (ht : irrT j h e = true) : GalRepW.CoefIrr ℓ h :=
  have hI := irrMod_of j h e hm hd ht
  ⟨hI.1, hI.2.1, N, fun a b ha hb hp => hI.2.2 a b ha hb (by rw [hM] at hp; exact hp)⟩

end IrrModT

#print axioms IrrModT.anyT
#print axioms IrrModT.or_true_l
#print axioms IrrModT.or_true_r
#print axioms IrrModT.anyT_true
#print axioms IrrModT.irrT
#print axioms IrrModT.deg_unique
#print axioms IrrModT.irrMod_of
#print axioms IrrModT.or_cases
#print axioms IrrModT.anyT_sound
#print axioms IrrModT.fac_of_not
#print axioms IrrModT.coefIrr_of
