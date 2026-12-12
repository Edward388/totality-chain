/-
  lang/IrrFind — a decidable irreducibility test over a finite field and a choice-free search for an irreducible
  polynomial (LGL P2d-0, T4, Tr23e-5a: the levels of the unramified tower are given by a function m ↦ h_m, so
  existence statements must be turned into a computed polynomial without the axiom of choice). Let K be a field
  with a zero test, 1 ≠ 0, and E a list of all its elements. For l monic of degree e + 1,
      irrB l e = true  ⇔  l irreducible                                             (irrB_sound, irrB_complete)
  (no monic candidate of degree 1, …, e divides l: FinFac.tst over FinFac.cands). pick D C is the first t ∈ C with
  t ++ [1] irreducible of degree D + 1; if some list of length D + 1 gives an irreducible t ++ [1], then
  pick D (allL E (D + 1)) has length D + 1 and is irreducible (find_irr).
    noneB, none_mem, none_of, irrB, irrB_sound, lt_false, irrB_complete, pick, pick_spec, find_irr
  Lean 4 core plus lang/FinFac; proofs by hand (lib_ring), no axioms.
-/
import lang.FinFac

namespace IrrFind

open DetChain
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open ResEuclid (FieldT)
open MonicD (MonicD)
open FinFac (tst cands allL)

theorem lt_false (k' e k : Nat) (h : k' + (e + 1) = k + 1) (hk : k + 1 ≤ e) : False :=
  Nat.lt_irrefl e (Nat.le_trans (Nat.le_trans (Nat.le_add_left (e + 1) k') (Nat.le_of_eq h)) hk)

section
variable {R : Type} (K : CRing R) (F : FieldT K)

/-- no candidate in C divides l. -/
def noneB (l : List R) : List (List R) → Bool
  | [] => true
  | t :: C => cond (tst K F t l) false (noneB l C)

theorem none_mem (l : List R) : ∀ C : List (List R), noneB K F l C = true → ∀ t, t ∈ C → tst K F t l = false
  | [], _, t, ht => (IrrProd.nil_false t ht).elim
  | c :: C, h, t, ht => by
    revert h
    show cond (tst K F c l) false (noneB K F l C) = true → tst K F t l = false
    cases hc : tst K F c l with
    | true => intro h; exact Bool.noConfusion h
    | false =>
      intro h
      cases ht with
      | head => exact hc
      | tail _ h2 => exact none_mem l C h t h2

theorem none_of (l : List R) : ∀ C : List (List R), (∀ t, t ∈ C → tst K F t l = false) → noneB K F l C = true
  | [], _ => rfl
  | c :: C, h => by
    show cond (tst K F c l) false (noneB K F l C) = true
    rw [h c (List.Mem.head _)]
    exact none_of l C (fun t ht => h t (List.Mem.tail _ ht))

/-- the irreducibility test for l monic of degree e + 1. -/
def irrB (E : List R) (l : List R) (e : Nat) : Bool := noneB K F l (cands E e)

/-- **soundness of the test.** -/
theorem irrB_sound (h10 : K.one = K.zero → False) (E : List R) (hE : ∀ x : R, x ∈ E) (l : List R) (e : Nat)
    (hl : MonicD K l (e + 1)) (hb : irrB K F E l e = true) : LibIrrDomain.Irr (polRing K F.Z) (mk K F.Z l) := by
  apply FinFac.irr_of_nodiv K F h10 l e hl
  intro dm k hdm hk hdv
  have hGD : mk K F.Z (MonicD.firstN K dm.1 (k + 1) ++ [K.one]) = dm :=
    (mk_eq K F.Z _ _ (ext_symm K _ _ (MonicD.monic_split K (k + 1) dm.1 hdm))).trans (mk_val K F.Z dm)
  have hmem := FinFac.mem_cands E hE e k (MonicD.firstN K dm.1 (k + 1)) (MonicD.len_firstN K (k + 1) dm.1) hk
  have hc := FinFac.tst_complete K F (MonicD.firstN K dm.1 (k + 1)) l (by rw [hGD]; exact hdv)
  rw [none_mem K F l (cands E e) hb _ hmem] at hc
  exact Bool.noConfusion hc

/-- **completeness of the test.** -/
theorem irrB_complete (h10 : K.one = K.zero → False) (E : List R) (l : List R) (e : Nat)
    (hl : MonicD K l (e + 1)) (hirr : LibIrrDomain.Irr (polRing K F.Z) (mk K F.Z l)) : irrB K F E l e = true := by
  apply none_of K F l (cands E e)
  intro t ht
  obtain ⟨k, hk, hke⟩ := FinFac.len_cands E e t ht
  have hdm : MonicD K (t ++ [K.one]) (k + 1) := by
    rw [← hk]
    exact ⟨NormCoprime.coef_app_len K K.one t, NormCoprime.coef_app_gt K K.one t⟩
  cases htt : tst K F t l with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨v, hv⟩ := FinFac.tst_sound K F t l htt
    cases hirr _ _ hv with
    | inl hu =>
      obtain ⟨w, hw⟩ := hu
      exact NormCoprime.monic_not_unit K F.Z h10 (mk K F.Z (t ++ [K.one])) w k
        (MonicD.monic_ext K _ _ (k + 1) (ext_symm K _ _ (ext_mk K F.Z (t ++ [K.one]))) hdm) hw
    | inr hu =>
      obtain ⟨w, hw⟩ := hu
      have e5 : mk K F.Z (t ++ [K.one]) = (polRing K F.Z).mul (mk K F.Z l) w := by
        have e6 : mk K F.Z (t ++ [K.one]) = (polRing K F.Z).mul (mk K F.Z (t ++ [K.one])) ((polRing K F.Z).mul v w) := by
          rw [hw]
          lib_ring
        rw [e6, hv]
        lib_ring
      obtain ⟨_, k', _, hk', _⟩ := IrrProd.cofactor_gen K F h10 (t ++ [K.one]) l e hl w (k + 1) hdm e5
      exact lt_false k' e k hk' hke

/-- the first t ∈ C with t ++ [1] irreducible of degree D + 1. -/
def pick (E : List R) (D : Nat) : List (List R) → List R
  | [] => []
  | t :: C => cond (irrB K F E (t ++ [K.one]) D) t (pick E D C)

theorem pick_spec (E : List R) (D : Nat) : ∀ C : List (List R),
    (Exists fun t => t ∈ C ∧ irrB K F E (t ++ [K.one]) D = true) →
    pick K F E D C ∈ C ∧ irrB K F E (pick K F E D C ++ [K.one]) D = true
  | [], ⟨t, ht, _⟩ => (IrrProd.nil_false t ht).elim
  | c :: C, ⟨t, ht, htb⟩ => by
    cases hc : irrB K F E (c ++ [K.one]) D with
    | true =>
      have e1 : pick K F E D (c :: C) = c := by
        show cond (irrB K F E (c ++ [K.one]) D) c (pick K F E D C) = c
        rw [hc]
        rfl
      rw [e1]
      exact And.intro (List.Mem.head _) hc
    | false =>
      have e1 : pick K F E D (c :: C) = pick K F E D C := by
        show cond (irrB K F E (c ++ [K.one]) D) c (pick K F E D C) = pick K F E D C
        rw [hc]
        rfl
      rw [e1]
      have ht' : t ∈ C := by
        cases ht with
        | head => rw [hc] at htb; exact Bool.noConfusion htb
        | tail _ h2 => exact h2
      obtain ⟨h1, h2⟩ := pick_spec E D C ⟨t, ht', htb⟩
      exact And.intro (List.Mem.tail _ h1) h2

/-- **a computed irreducible polynomial**: if some t of length D + 1 has t ++ [1] irreducible, then so has
  pick D (allL E (D + 1)). -/
theorem find_irr (h10 : K.one = K.zero → False) (E : List R) (hE : ∀ x : R, x ∈ E) (D : Nat) (t : List R)
    (ht : t.length = D + 1) (hirr : LibIrrDomain.Irr (polRing K F.Z) (mk K F.Z (t ++ [K.one]))) :
    (pick K F E D (allL E (D + 1))).length = D + 1 ∧
      LibIrrDomain.Irr (polRing K F.Z) (mk K F.Z (pick K F E D (allL E (D + 1)) ++ [K.one])) := by
  have hm : ∀ s : List R, s.length = D + 1 → MonicD K (s ++ [K.one]) (D + 1) := fun s hs => by
    rw [← hs]
    exact ⟨NormCoprime.coef_app_len K K.one s, NormCoprime.coef_app_gt K K.one s⟩
  obtain ⟨h1, h2⟩ := pick_spec K F E D (allL E (D + 1))
    ⟨t, FinFac.mem_allL E hE (D + 1) t ht, irrB_complete K F h10 E (t ++ [K.one]) D (hm t ht) hirr⟩
  have hl := FinFac.len_allL E (D + 1) _ h1
  exact And.intro hl (irrB_sound K F h10 E hE _ D (hm _ hl) h2)

end

end IrrFind

#print axioms IrrFind.lt_false
#print axioms IrrFind.noneB
#print axioms IrrFind.none_mem
#print axioms IrrFind.none_of
#print axioms IrrFind.irrB
#print axioms IrrFind.irrB_sound
#print axioms IrrFind.irrB_complete
#print axioms IrrFind.pick
#print axioms IrrFind.pick_spec
#print axioms IrrFind.find_irr
