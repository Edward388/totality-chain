/-
  lib/acc/AccIrrB.lean — T46 shared library (window-5 request TLA9f, step 2): a finite irreducibility test for a monic
  polynomial h ++ [1] over a field F (zero test and inverses, ResEuclid.FieldT) with a complete element list E, and its
  soundness. irrB K F E h checks, for every degree d from 1 to |h| - 1 and every monic m = mb ++ [1] with mb a vector of
  length d over E, that the remainder of h ++ [1] modulo m (MonicDiv.divM) is not all zero. irr_of_irrB: if the test
  returns true then ResField.Irr K F h (every factorisation of h ++ [1] has a unit factor), so ResField.resField and
  LibAccFFPoly.ffPoly apply. Proof: a factorisation e s = h ++ [1] without unit factor has top coefficients c, c' and
  degrees 1 ≤ deg e ≤ |h| - 1; c⁻¹ e is monic and divides h ++ [1], so its remainder (lang/PolQuot.red_congr) is zero.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccQElems
import lang.ResField

namespace LibAccIrrB
open DetChain LibRing
open Found.Mot57 (coef Ext ext_symm ext_trans ext_refl trim cz)
open Found.Mot58 (addR scal mulR coef_scal mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk mk_val)
open ResEuclid (FieldT topNZ topNZ_none topNZ_some mk_nil_ext)
open PolQuot (Gm red red_short red_congr cg_of_eq)

section
variable {R : Type} (K : CRing R) (F : FieldT K)

/-- every entry passes the zero test. -/
def allZ : List R → Bool
  | [] => true
  | a :: l => cond (F.Z.isZ a) (allZ l) false

/-- no monic m = mb ++ [1] with mb in the list divides g (nonzero remainder). -/
def noDiv (g : List R) : List (List R) → Bool
  | [] => true
  | mb :: M => cond (allZ K F (MonicDiv.divM K mb g).2) false (noDiv g M)

/-- the test for all degrees 1..n. -/
def upTo (E : List R) (g : List R) : Nat → Bool
  | 0 => true
  | d + 1 => cond (noDiv K F g (LibAccQElems.vecs E (d + 1))) (upTo E g d) false

/-- **the irreducibility test** for h ++ [1]. -/
def irrB (E : List R) : List R → Bool
  | [] => true
  | a :: h => upTo K F E ((a :: h) ++ [K.one]) h.length

theorem noDiv_mem (g : List R) {mb : List R} : ∀ {M : List (List R)}, noDiv K F g M = true → mb ∈ M →
    allZ K F (MonicDiv.divM K mb g).2 = false
  | [], _, hm => absurd hm List.not_mem_nil
  | m :: M, hn, hm => by
    have hn' : cond (allZ K F (MonicDiv.divM K m g).2) false (noDiv K F g M) = true := hn
    cases e : allZ K F (MonicDiv.divM K m g).2 with
    | true => rw [e] at hn'; exact nomatch hn'
    | false =>
      rw [e] at hn'
      cases hm with
      | head => exact e
      | tail _ h' => exact noDiv_mem g hn' h'

theorem upTo_get (E g : List R) : ∀ n d, upTo K F E g n = true → 1 ≤ d → d ≤ n → noDiv K F g (LibAccQElems.vecs E d) = true
  | 0, d, _, h1, h2 => absurd (Nat.le_trans h1 h2) (Nat.not_succ_le_zero 0)
  | n + 1, d, hu, h1, h2 => by
    have hu' : cond (noDiv K F g (LibAccQElems.vecs E (n + 1))) (upTo K F E g n) false = true := hu
    cases e : noDiv K F g (LibAccQElems.vecs E (n + 1)) with
    | false => rw [e] at hu'; exact nomatch hu'
    | true =>
      rw [e] at hu'
      cases Nat.lt_or_ge d (n + 1) with
      | inl hl => exact upTo_get E g n d hu' h1 (Nat.le_of_lt_succ hl)
      | inr hg => rw [Nat.le_antisymm h2 hg]; exact e

theorem allZ_of_ext : ∀ l : List R, Ext K l [] → allZ K F l = true
  | [], _ => rfl
  | a :: l, h => by
    have ha : a = K.zero := h 0
    show cond (F.Z.isZ a) (allZ K F l) false = true
    rw [ha, F.Z.zero]
    exact allZ_of_ext l (fun i => h (i + 1))

theorem trim_app (c : R) (hc : F.Z.isZ c = false) : ∀ l : List R, trim F.Z.isZ (l ++ [c]) = l ++ [c]
  | [] => by show (match F.Z.isZ c with | true => [] | false => [c]) = [c]; rw [hc]
  | a :: l => by
    show cz F.Z.isZ a (trim F.Z.isZ (l ++ [c])) = a :: (l ++ [c])
    rw [trim_app c hc l]
    cases l with
    | nil => rfl
    | cons _ _ => rfl

theorem scal_app (a c : R) : ∀ l : List R, scal K a (l ++ [c]) = scal K a l ++ [K.mul a c]
  | [] => rfl
  | b :: l => congrArg (K.mul a b :: ·) (scal_app a c l)

theorem scal_inv (a b : R) (hab : K.mul a b = K.one) : ∀ l : List R, scal K a (scal K b l) = l
  | [] => rfl
  | x :: l => by
    show K.mul a (K.mul b x) :: scal K a (scal K b l) = x :: l
    rw [scal_inv a b hab l]
    have : K.mul a (K.mul b x) = x := by
      calc K.mul a (K.mul b x) = K.mul (K.mul a b) x := by lib_ring
        _ = x := by rw [hab]; lib_ring
    rw [this]

theorem len_scal (a : R) : ∀ l : List R, (scal K a l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_scal a l)

theorem ext_mul1 (c : R) (X : List R) : Ext K (mulR K [c] X) (scal K c X) := fun i => by
  show coef K (addR K (scal K c X) (K.zero :: [])) i = coef K (scal K c X) i
  rw [Found.Mot58.coef_add]
  have z : coef K (K.zero :: ([] : List R)) i = K.zero := by cases i with | zero => rfl | succ j => cases j <;> rfl
  rw [z]; lib_ring

/-- a constant with a nonzero top coefficient is a unit. -/
theorem unit_of_const (e : PolT K F.Z) (c : R) (hc : F.Z.isZ c = false) (he : Ext K e.1 [c]) :
    Exists fun w : PolT K F.Z => (polRing K F.Z).mul e w = (polRing K F.Z).one := by
  refine ⟨mk K F.Z [F.inv c], ?_⟩
  have e1 : e = mk K F.Z [c] := (mk_val K F.Z e).symm.trans (mk_eq K F.Z _ _ he)
  rw [e1, ← HenselDeg.mk_cmul]
  have : K.mul c (F.inv c) = K.one := (K.mul_comm _ _).trans (F.inv_mul c hc)
  rw [this]; rfl

theorem len_app1 (c : R) : ∀ l : List R, (l ++ [c]).length = l.length + 1
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_app1 c l)

/-- **Soundness of the irreducibility test.** -/
theorem irr_of_irrB (E : List R) (hE : ∀ x, x ∈ E) (h : List R) (hb : irrB K F E h = true) : ResField.Irr K F h := by
  intro e s hes
  cases h1 : F.Z.isZ K.one with
  | true =>
    have h10 : K.one = K.zero := F.Z.sound _ h1
    refine Or.inl ⟨(polRing K F.Z).zero, ?_⟩
    have hp : (polRing K F.Z).one = (polRing K F.Z).zero := Subtype.ext (by
      show (match F.Z.isZ K.one with | true => [] | false => [K.one]) = []
      rw [h1])
    rw [hp]; exact mul_zero _ _
  | false =>
  have hG : (Gm K F h).1 = h ++ [K.one] := trim_app K F K.one h1 h
  have hGne : ∀ z : PolT K F.Z, z = (polRing K F.Z).zero → (polRing K F.Z).mul z s = Gm K F h → False := fun z hz hm => by
    have e0 : (Gm K F h).1 = ([] : List R) := by rw [← hm, hz]; show ((polRing K F.Z).mul (polRing K F.Z).zero s).1 = []; rw [zero_mul' (polRing K F.Z) s]; rfl
    rw [hG] at e0
    have := congrArg List.length e0
    rw [len_app1] at this
    exact Nat.noConfusion this
  cases te : topNZ K F e.1 with
  | none =>
    exact False.elim (hGne e ((mk_val K F.Z e).symm.trans (mk_nil_ext K F e.1 (topNZ_none K F e.1 te))) hes)
  | some bce =>
  have hSe := topNZ_some K F e.1 bce te
  cases ts : topNZ K F s.1 with
  | none =>
    have s0 : s = (polRing K F.Z).zero := (mk_val K F.Z s).symm.trans (mk_nil_ext K F s.1 (topNZ_none K F s.1 ts))
    have : (polRing K F.Z).mul s e = Gm K F h := ((polRing K F.Z).mul_comm s e).trans hes
    exact False.elim (by
      have e0 : (Gm K F h).1 = ([] : List R) := by
        rw [← hes, s0]; show ((polRing K F.Z).mul e (polRing K F.Z).zero).1 = []; rw [mul_zero (polRing K F.Z) e]; rfl
      rw [hG] at e0
      have := congrArg List.length e0
      rw [len_app1] at this
      exact Nat.noConfusion this)
  | some bcs =>
  have hSs := topNZ_some K F s.1 bcs ts
  cases hbe : bce.1 with
  | nil =>
    refine Or.inl (unit_of_const K F e bce.2 hSe.1 ?_)
    have := hSe.2.1; rw [hbe] at this; exact this
  | cons x t =>
  cases hbs : bcs.1 with
  | nil =>
    refine Or.inr (unit_of_const K F s bcs.2 hSs.1 ?_)
    have := hSs.2.1; rw [hbs] at this; exact this
  | cons y u =>
  -- the product of the two top forms equals h ++ [1] coefficientwise
  have hprod : Ext K (h ++ [K.one]) (mulR K (bce.1 ++ [bce.2]) (bcs.1 ++ [bcs.2])) := by
    have a1 : Ext K (Gm K F h).1 (mulR K e.1 s.1) := by
      rw [← hes]; exact ext_mk K F.Z _
    rw [hG] at a1
    exact ext_trans K _ _ _ a1 (ext_trans K _ _ _ (mul_congr_r K _ _ hSs.2.1 e.1) (mul_congr_l K _ e.1 _ hSe.2.1))
  have hdeg : bcs.1.length + bce.1.length ≤ h.length := by
    cases Nat.lt_or_ge h.length (bcs.1.length + bce.1.length) with
    | inr hg => exact hg
    | inl hl =>
      have t := hprod (bcs.1.length + bce.1.length)
      rw [ResField.coef_topg K bcs.1 bcs.2 bce.2 bce.1] at t
      exact False.elim (ResField.nz_mul K F bce.2 bcs.2 (F.inv bcs.2) hSe.1 (F.inv_mul bcs.2 hSs.1)
        (t.symm.trans (PolQuot.coef_len K _ _ (by rw [len_app1]; exact hl))))
  -- the monic divisor
  have hic : K.mul bce.2 (F.inv bce.2) = K.one := (K.mul_comm _ _).trans (F.inv_mul bce.2 hSe.1)
  have hmb : bce.1 ++ [bce.2] = scal K bce.2 (scal K (F.inv bce.2) bce.1 ++ [K.one]) := by
    rw [scal_app, scal_inv K bce.2 (F.inv bce.2) hic]
    have : K.mul bce.2 K.one = bce.2 := by lib_ring
    rw [this]
  let mb := scal K (F.inv bce.2) bce.1
  have he2 : e = (polRing K F.Z).mul (mk K F.Z [bce.2]) (Gm K F mb) := by
    rw [← HenselDeg.mk_mul]
    refine (mk_val K F.Z e).symm.trans (mk_eq K F.Z _ _ (ext_trans K _ _ _ hSe.2.1 ?_))
    rw [hmb]
    exact ext_symm K _ _ (ext_mul1 K _ _)
  have hcg : PolQuot.Cg (polRing K F.Z) (Gm K F mb) (Gm K F h) (polRing K F.Z).zero :=
    ⟨(polRing K F.Z).mul (mk K F.Z [bce.2]) s, by rw [← hes, he2]; lib_ring⟩
  have hred : red K F mb (Gm K F h) = (polRing K F.Z).zero :=
    (red_congr K F mb _ _ hcg).trans (red_short K F mb _ (Nat.zero_le _))
  have hrem : Ext K (MonicDiv.divM K mb (h ++ [K.one])).2 [] := by
    have := HenselDeg.ext_of_mk K F.Z _ [] (by
      show mk K F.Z (MonicDiv.divM K mb (Gm K F h).1).2 = mk K F.Z []
      exact hred.trans (Subtype.ext rfl))
    rw [hG] at this; exact this
  have hz := allZ_of_ext K F _ hrem
  have hlen : mb.length = bce.1.length := len_scal K _ _
  have hd1 : 1 ≤ mb.length := by rw [hlen, hbe]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hs1 : 1 ≤ bcs.1.length := by rw [hbs]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hd2 : mb.length + 1 ≤ h.length := by
    rw [hlen]
    exact Nat.le_trans (Nat.add_le_add_left hs1 _) (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) hdeg)
  have hn : noDiv K F (h ++ [K.one]) (LibAccQElems.vecs E mb.length) = true := by
    cases h with
    | nil => exact absurd (Nat.le_trans (Nat.succ_le_succ hd1) hd2) (Nat.not_succ_le_zero 1)
    | cons a h' => exact upTo_get K F E _ _ _ hb hd1 (Nat.le_of_succ_le_succ hd2)
  have hm : mb ∈ LibAccQElems.vecs E mb.length := LibAccQElems.mem_vecs E hE mb
  rw [noDiv_mem K F _ hn hm] at hz
  exact nomatch hz
end

end LibAccIrrB

#print axioms LibAccIrrB.irr_of_irrB
#print axioms LibAccIrrB.noDiv_mem
#print axioms LibAccIrrB.upTo_get
#print axioms LibAccIrrB.allZ_of_ext
#print axioms LibAccIrrB.trim_app
#print axioms LibAccIrrB.scal_app
#print axioms LibAccIrrB.scal_inv
#print axioms LibAccIrrB.len_scal
#print axioms LibAccIrrB.ext_mul1
#print axioms LibAccIrrB.unit_of_const
#print axioms LibAccIrrB.len_app1
