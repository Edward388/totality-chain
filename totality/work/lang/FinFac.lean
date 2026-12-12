/-
  lang/FinFac — the factor oracle over finite fields (LGL P2d-0, T4, Tr23a: toward the l-adic layer). Let K be a
  field with a zero test (ResEuclid.FieldT), 1 ≠ 0, and E a list containing every element of K. Then every monic
  l ∈ K[x] of degree e + 1 has an irreducible monic factor of positive degree:
      ∃ H, H monic of degree e′ + 1,  H irreducible,  H ∣ l.                                       (fac_fin)
  Search: the monic candidates h ++ [1] of degree 1, …, e (all lists h over E, cands) are tested by the remainder
  of l modulo h ++ [1] (tst: PolQuotZ.red is empty); a hit has smaller degree and we recurse; if there is no hit,
  any factorization of l into two non-units gives a monic divisor of degree ≤ e (TragerIrr.unit_or_monic,
  SplitField.top_one_gen), which is a candidate and passes the test (tst_complete), so l is irreducible
  (irr_of_nodiv). For ℤ/p (lang/ZpField) the list of all elements is allZp, so ℤ/p has the oracle (facOr_Zp).
    le_cases, lt_succ_cases, mem_map_of, ext1, allL, cands, mem_ext1, len_ext1, mem_allL, len_allL, mem_cands,
    len_cands, tst, tst_sound, tst_complete, search, irr_of_nodiv, fac_fin, mem_natL, allZp, mem_allZp, facOr_Zp
  Lean 4 core plus lang/OracleLift, lang/SimpleSplit, lang/ZpField, lang/GaussDesc; proofs by hand (lib_ring),
  no axioms.
-/
import lang.SimpleSplit
import lang.ZpField

namespace FinFac

open DetChain
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (scal mulR coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open HenselDeg (mk_mul mk_scal mk_cmul ext_of_mk)
open ResEuclid (FieldT)
open MonicD (MonicD)

theorem le_cases : ∀ a b : Nat, a ≤ b + 1 → a = b + 1 ∨ a ≤ b
  | 0, _, _ => Or.inr (Nat.zero_le _)
  | a + 1, 0, h =>
    match a, Nat.le_of_succ_le_succ h with
    | 0, _ => Or.inl rfl
    | _ + 1, h' => absurd h' (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h =>
    (le_cases a b (Nat.le_of_succ_le_succ h)).elim (fun e => Or.inl (congrArg Nat.succ e))
      (fun e => Or.inr (Nat.succ_le_succ e))

theorem lt_succ_cases (k M : Nat) (h : k < M + 1) : k = M ∨ k < M :=
  (le_cases (k + 1) M h).elim (fun e => Or.inl (Nat.succ.inj e)) (fun e => Or.inr e)

section lists
variable {X Y : Type}

theorem mem_map_of (g : X → Y) (y : X) : ∀ l : List X, y ∈ l → g y ∈ l.map g
  | [], h => (IrrProd.nil_false y h).elim
  | x :: l, h => by
    show g y ∈ g x :: l.map g
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail (g x) (mem_map_of g y l h')

/-- a :: t for a ∈ E, t ∈ L. -/
def ext1 : List X → List (List X) → List (List X)
  | [], _ => []
  | a :: E, L => L.map (List.cons a) ++ ext1 E L

/-- all lists of length k over E. -/
def allL (E : List X) : Nat → List (List X)
  | 0 => [[]]
  | k + 1 => ext1 E (allL E k)

/-- all lists of length 1, …, e over E. -/
def cands (E : List X) : Nat → List (List X)
  | 0 => []
  | e + 1 => allL E (e + 1) ++ cands E e

theorem mem_ext1 (a : X) (t : List X) (L : List (List X)) (ht : t ∈ L) : ∀ E : List X, a ∈ E → (a :: t) ∈ ext1 E L
  | [], h => (IrrProd.nil_false a h).elim
  | b :: E, h => by
    show (a :: t) ∈ L.map (List.cons b) ++ ext1 E L
    cases h with
    | head => exact PrimQ.mem_appL _ _ _ (mem_map_of (List.cons a) t L ht)
    | tail _ h' => exact PrimQ.mem_appR _ _ _ (mem_ext1 a t L ht E h')

theorem len_ext1 (k : Nat) (L : List (List X)) (hL : ∀ u, u ∈ L → u.length = k) :
    ∀ (E : List X) (t : List X), t ∈ ext1 E L → t.length = k + 1
  | [], t, h => (IrrProd.nil_false t h).elim
  | b :: E, t, h => by
    cases PrimQ.mem_app_or t (ext1 E L) (L.map (List.cons b)) h with
    | inl h1 =>
      obtain ⟨u, hu, e⟩ := SimpleSplit.mem_map_rev (List.cons b) t L h1
      rw [← e]
      exact congrArg Nat.succ (hL u hu)
    | inr h2 => exact len_ext1 k L hL E t h2

theorem mem_allL (E : List X) (hE : ∀ x : X, x ∈ E) : ∀ (k : Nat) (t : List X), t.length = k → t ∈ allL E k
  | 0, [], _ => List.Mem.head _
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | k + 1, a :: t, h => mem_ext1 a t (allL E k) (mem_allL E hE k t (Nat.succ.inj h)) E (hE a)

theorem len_allL (E : List X) : ∀ (k : Nat) (t : List X), t ∈ allL E k → t.length = k
  | 0, t, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact (IrrProd.nil_false t h').elim
  | k + 1, t, h => len_ext1 k (allL E k) (len_allL E k) E t h

theorem mem_cands (E : List X) (hE : ∀ x : X, x ∈ E) : ∀ (e k : Nat) (t : List X), t.length = k + 1 → k + 1 ≤ e →
    t ∈ cands E e
  | 0, _, _, _, hk => absurd hk (Nat.not_succ_le_zero _)
  | e + 1, k, t, ht, hk => by
    show t ∈ allL E (e + 1) ++ cands E e
    cases le_cases (k + 1) e hk with
    | inl h1 => exact PrimQ.mem_appL _ _ _ (mem_allL E hE (e + 1) t (ht.trans h1))
    | inr h2 => exact PrimQ.mem_appR _ _ _ (mem_cands E hE e k t ht h2)

theorem len_cands (E : List X) : ∀ (e : Nat) (t : List X), t ∈ cands E e →
    Exists fun k : Nat => t.length = k + 1 ∧ k + 1 ≤ e
  | 0, t, h => (IrrProd.nil_false t h).elim
  | e + 1, t, h => by
    cases PrimQ.mem_app_or t (cands E e) (allL E (e + 1)) h with
    | inl h1 => exact ⟨e, len_allL E (e + 1) t h1, Nat.le_refl _⟩
    | inr h2 =>
      obtain ⟨k, hk, hke⟩ := len_cands E e t h2
      exact ⟨k, hk, Nat.le_succ_of_le hke⟩

end lists

section
variable {R : Type} (K : CRing R) (F : FieldT K)

/-- the divisibility test: the remainder of l modulo h ++ [1] is empty. -/
def tst (h l : List R) : Bool := QuotZT.isNil (PolQuotZ.red K F.Z h (mk K F.Z l)).1

theorem tst_sound (h l : List R) (ht : tst K F h l = true) :
    LibIrrDomain.Dvd' (polRing K F.Z) (mk K F.Z (h ++ [K.one])) (mk K F.Z l) := by
  have e0 : PolQuotZ.red K F.Z h (mk K F.Z l) = (polRing K F.Z).zero := by
    apply Subtype.ext
    revert ht
    show QuotZT.isNil (PolQuotZ.red K F.Z h (mk K F.Z l)).1 = true → _
    cases (PolQuotZ.red K F.Z h (mk K F.Z l)).1 with
    | nil => intro _; rfl
    | cons _ _ => intro hc; exact Bool.noConfusion hc
  have hs : mk K F.Z l = (polRing K F.Z).add ((polRing K F.Z).mul (mk K F.Z (MonicDiv.divM K h (mk K F.Z l).1).1)
      (mk K F.Z (h ++ [K.one]))) (PolQuotZ.red K F.Z h (mk K F.Z l)) := PolQuotZ.red_spec K F.Z h (mk K F.Z l)
  rw [e0] at hs
  exact Exists.intro (mk K F.Z (MonicDiv.divM K h (mk K F.Z l).1).1) (hs.trans (by lib_ring))

theorem tst_complete (h l : List R)
    (hd : LibIrrDomain.Dvd' (polRing K F.Z) (mk K F.Z (h ++ [K.one])) (mk K F.Z l)) : tst K F h l = true := by
  obtain ⟨s, hs⟩ := hd
  have c : PolQuot.Cg (polRing K F.Z) (mk K F.Z (h ++ [K.one])) (mk K F.Z l) (polRing K F.Z).zero :=
    Exists.intro s (by rw [hs]; lib_ring)
  have e1 := PolQuotZ.red_congr K F.Z h _ _ c
  rw [PolQuotZ.red_short K F.Z h (polRing K F.Z).zero (Nat.zero_le _)] at e1
  show QuotZT.isNil (PolQuotZ.red K F.Z h (mk K F.Z l)).1 = true
  rw [e1]
  rfl

theorem search (l : List R) : ∀ C : List (List R),
    (Exists fun t => t ∈ C ∧ tst K F t l = true) ∨ (∀ t, t ∈ C → tst K F t l = false)
  | [] => Or.inr (fun t h => (IrrProd.nil_false t h).elim)
  | c :: C => by
    cases hc : tst K F c l with
    | true => exact Or.inl ⟨c, List.Mem.head _, hc⟩
    | false =>
      cases search l C with
      | inl h1 =>
        obtain ⟨t, ht, e⟩ := h1
        exact Or.inl ⟨t, List.Mem.tail c ht, e⟩
      | inr h2 =>
        refine Or.inr (fun t ht => ?_)
        cases ht with
        | head => exact hc
        | tail _ h3 => exact h2 t h3

/-- **no monic divisor of degree 1, …, e ⇒ irreducible.** -/
theorem irr_of_nodiv (h10 : K.one = K.zero → False) (l : List R) (e : Nat) (hl : MonicD K l (e + 1))
    (hno : ∀ (dm : PolT K F.Z) (k : Nat), MonicD K dm.1 (k + 1) → k + 1 ≤ e →
      LibIrrDomain.Dvd' (polRing K F.Z) dm (mk K F.Z l) → False) :
    LibIrrDomain.Irr (polRing K F.Z) (mk K F.Z l) := fun d f hdf => by
  have hdz : d = (polRing K F.Z).zero → False := fun h0 => by
    rw [h0] at hdf
    exact SplitField.monic_nz K h10 F.Z l (e + 1) hl (hdf.trans (by lib_ring))
  have hfz : f = (polRing K F.Z).zero → False := fun h0 => by
    rw [h0] at hdf
    exact SplitField.monic_nz K h10 F.Z l (e + 1) hl (hdf.trans (by lib_ring))
  cases TragerIrr.unit_or_monic K F d hdz with
  | inl hu => exact Or.inl hu
  | inr hd =>
  cases TragerIrr.unit_or_monic K F f hfz with
  | inl hu => exact Or.inr hu
  | inr hf =>
  obtain ⟨c, dm, e1, hd1, hdm⟩ := hd
  obtain ⟨c', fm, e2, hf1, hfm⟩ := hf
  exfalso
  have e3 : mk K F.Z l = mk K F.Z (scal K (K.mul c c') (mulR K dm.1 fm.1)) := by
    rw [hdf, hd1, hf1, mk_scal, mk_cmul, mk_mul, mk_val, mk_val]
    lib_ring
  have hP := MonicD.mul_monic K fm.1 (e2 + 1) hfm (e1 + 1) dm.1 hdm
  obtain ⟨_, hdeg⟩ := SplitField.top_one_gen K h10 _ _ _ _ _ hP hl (ext_of_mk K F.Z _ _ e3)
  have hle : e1 + 1 ≤ e := by
    have e4 : e1 + 1 + e2 + 1 = e + 1 := (FTAChain.nadd_assoc (e1 + 1) e2 1).symm.trans hdeg
    exact Nat.le_trans (Nat.le_add_right (e1 + 1) e2) (Nat.le_of_succ_le_succ (Nat.le_of_eq e4))
  apply hno dm e1 hdm hle
  refine Exists.intro ((polRing K F.Z).mul (mk K F.Z [K.mul c c']) fm) ?_
  rw [hdf, hd1, hf1, mk_cmul]
  lib_ring

/-- **the factor oracle over a finite field.** -/
theorem fac_fin (h10 : K.one = K.zero → False) (E : List R) (hE : ∀ x : R, x ∈ E) :
    ∀ (N : Nat) (l : List R) (e : Nat), e + 1 ≤ N → MonicD K l (e + 1) →
    Exists fun H : PolT K F.Z => Exists fun e' : Nat =>
      MonicD K H.1 (e' + 1) ∧ LibIrrDomain.Irr (polRing K F.Z) H ∧ LibIrrDomain.Dvd' (polRing K F.Z) H (mk K F.Z l)
  | 0, _, _, hN, _ => absurd hN (Nat.not_succ_le_zero _)
  | N + 1, l, e, hN, hl => by
    cases search K F l (cands E e) with
    | inl hit =>
      obtain ⟨t, ht, htst⟩ := hit
      obtain ⟨k, hk, hke⟩ := len_cands E e t ht
      have hdm : MonicD K (t ++ [K.one]) (k + 1) := by
        rw [← hk]
        exact ⟨NormCoprime.coef_app_len K K.one t, NormCoprime.coef_app_gt K K.one t⟩
      obtain ⟨H, e', hH, hirr, hdv⟩ := fac_fin h10 E hE N (t ++ [K.one]) k
        (Nat.le_trans hke (Nat.le_of_succ_le_succ hN)) hdm
      obtain ⟨u, hu⟩ := hdv
      obtain ⟨v, hv⟩ := tst_sound K F t l htst
      refine ⟨H, e', hH, hirr, Exists.intro ((polRing K F.Z).mul u v) ?_⟩
      rw [hv, hu]
      lib_ring
    | inr hnone =>
      refine ⟨mk K F.Z l, e, MonicD.monic_ext K _ _ (e + 1) (ext_symm K _ _ (ext_mk K F.Z l)) hl, ?_,
        Exists.intro (polRing K F.Z).one (by lib_ring)⟩
      apply irr_of_nodiv K F h10 l e hl
      intro dm k hdm hk hdv
      have hGD : mk K F.Z (MonicD.firstN K dm.1 (k + 1) ++ [K.one]) = dm :=
        (mk_eq K F.Z _ _ (ext_symm K _ _ (MonicD.monic_split K (k + 1) dm.1 hdm))).trans (mk_val K F.Z dm)
      have hmem := mem_cands E hE e k (MonicD.firstN K dm.1 (k + 1)) (MonicD.len_firstN K (k + 1) dm.1) hk
      have hc := tst_complete K F (MonicD.firstN K dm.1 (k + 1)) l (by rw [hGD]; exact hdv)
      rw [hnone _ hmem] at hc
      exact Bool.noConfusion hc

end

theorem mem_natL : ∀ (M k : Nat), k < M → k ∈ RatGood.natL M
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | M + 1, k, h => by
    show k ∈ M :: RatGood.natL M
    cases lt_succ_cases k M h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr h2 => exact List.Mem.tail M (mem_natL M k h2)

/-- every element of ℤ/(m+1). -/
def allZp (m : Nat) : List (ZMod.Zp m) := (RatGood.natL (m + 1)).map (ZMod.mk m)

theorem mem_allZp (m : Nat) (x : ZMod.Zp m) : x ∈ allZp m := by
  rw [← ZMod.mk_val m x]
  exact mem_map_of (ZMod.mk m) x.val _ (mem_natL (m + 1) x.val x.property)

/-- **ℤ/p has the factor oracle.** -/
theorem facOr_Zp (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) :
    OracleLift.FacOr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) := fun l e hl _ _ _ =>
  fac_fin (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (GaussDesc.red_pnz j) (allZp (j + 1)) (mem_allZp (j + 1))
    (e + 1) l e (Nat.le_refl _) hl

end FinFac

#print axioms FinFac.le_cases
#print axioms FinFac.lt_succ_cases
#print axioms FinFac.mem_map_of
#print axioms FinFac.ext1
#print axioms FinFac.allL
#print axioms FinFac.cands
#print axioms FinFac.mem_ext1
#print axioms FinFac.len_ext1
#print axioms FinFac.mem_allL
#print axioms FinFac.len_allL
#print axioms FinFac.mem_cands
#print axioms FinFac.len_cands
#print axioms FinFac.tst
#print axioms FinFac.tst_sound
#print axioms FinFac.tst_complete
#print axioms FinFac.search
#print axioms FinFac.irr_of_nodiv
#print axioms FinFac.fac_fin
#print axioms FinFac.mem_natL
#print axioms FinFac.allZp
#print axioms FinFac.mem_allZp
#print axioms FinFac.facOr_Zp
