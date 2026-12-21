/-
  lib/acc/AccEasyForm.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the advice-easy case in the
  form of the easy-witness frame (Found.Pnp824.EasyAcc). lv_rs: restriction does not increase the number of variable
  leaves. easy_form: from EasyAdvK and a hall hypothesis (formulas C of size ≤ S, ≤ L leaves, depth ≤ d, moduli ≤ Mh
  computing the bit language after the prefix enc G K A bs) one gets a witness y0 = tabA m f with f = clampV m
  (rs |pre| pre C): moduli ≤ Mh, variables below m, szA f ≤ S + 2L, lvA f ≤ L, dpA f ≤ d + 2,
  mzP f + 1 ≤ 2 (S + 3L) and |encAP f []| + 1 ≤ (m + Mh + 5)(mzP f + 1); the advice satisfies
  (|A| + 1) 2^m ≤ |F| with entries below 2^m.
    lv_rs, lvL_rs, easy_form
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccClampV

namespace LibAccEasyForm
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccEwDegOps
open LibAccAdvice LibAccLChk LibAccEncGBit LibAccRestrict LibAccLBit LibAccLBitAdv LibAccAdvEasy LibAccAmpG
open LibAccTabRestrict LibAccFieldTable LibKumTower LibAccModelTr LibAccHardF LibAccTailCount LibAccToLC
open LibAccAFCode LibAccEncLenA LibAccClampV LibAccAdvClamp LibAccLayerC

mutual
theorem lv_rs (k : Nat) (a : List Bool) : ∀ f : AF, LibAccRestrict.lvA (rs k a f) ≤ LibAccRestrict.lvA f
  | .var i => by
    show LibAccRestrict.lvA (match Nat.blt i k with | true => cst (nthB a i) | false => .var (i - k)) ≤ 1
    cases Nat.blt i k with
    | true => cases nthB a i <;> exact Nat.zero_le _
    | false => exact Nat.le_refl _
  | .neg f => lv_rs k a f
  | .andG l => lvL_rs k a l
  | .orG l => lvL_rs k a l
  | .modG _ l => lvL_rs k a l
theorem lvL_rs (k : Nat) (a : List Bool) : ∀ l : AFL, LibAccRestrict.lvL (rsL k a l) ≤ LibAccRestrict.lvL l
  | .nil => Nat.zero_le _
  | .cons f l => Nat.add_le_add (lv_rs k a f) (lvL_rs k a l)
end

/-- **The advice-easy case in the form of EasyAcc.** -/
theorem easy_form {R : Type} (V : List Bool → List Bool → Bool) (F : FFData R) (t m q W Mm K : Nat) (x : List Bool)
    (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t))
    (enc : AF → Nat → List Nat → List Bool → List Bool) (Mh S L d : Nat)
    (hall : ∀ (G : AF) (A : List Nat) (bs : List Bool), ∃ C : AF,
      ModLe Mh C ∧ szA C ≤ S ∧ LibAccRestrict.lvA C ≤ L ∧ dpA C ≤ d ∧
      ∀ j, j < 2 ^ m → evA (asgB (enc G K A bs ++ getW (cube m) j)) C = bitLB F t q G K A bs (2 ^ m) j)
    (h : EasyAdvK V F t (2 ^ m) q W Mm K x) :
    ∃ y0 : List Bool, y0.length = 2 ^ m ∧ V x y0 = true ∧ ∃ G : AF, ModLe Mm G ∧
      3 * szA G + LibAccAFSubst.lvA G ≤ W ∧ ∃ A : List Nat, (A.length + 1) * 2 ^ m ≤ F.els.length ∧
      (∀ a, a ∈ A → a < 2 ^ m) ∧
      ∃ f : AF, ModLe Mh f ∧ VarB m f ∧ szA f ≤ S + L + L ∧ LibAccRestrict.lvA f ≤ L ∧ dpA f ≤ d + 2 ∧
        mzP f + 1 ≤ 2 * (S + L + L + L) ∧ (encAP f []).length + 1 ≤ (m + Mh + 5) * (mzP f + 1) ∧
        tabA m f = y0 :=
  match h with
  | ⟨y0, hy, hV, G, hM, hW, hK, hD⟩ =>
    match adv_clamp F t (2 ^ m) q K G y0 hy hD with
    | ⟨A, hA, hAl, hu⟩ =>
      match hall G A (advB A y0) with
      | ⟨C, hMC, hS, hL, hd, hC⟩ =>
        let g := rs (enc G K A (advB A y0)).length (enc G K A (advB A y0)) C
        have htab : tabA m g = y0 :=
          tab_rs C _ m y0 hy (fun j hj => (hC j hj).trans (bitLB_eq F t q (2 ^ m) hq G K A y0 hy hK hu j))
        have hgS : szA g ≤ S + L := Nat.le_trans (sz_rs _ _ C) (Nat.add_le_add hS hL)
        have hgL : LibAccRestrict.lvA g ≤ L := Nat.le_trans (lv_rs _ _ C) hL
        have hfS : szA (clampV m g) ≤ S + L + L := Nat.le_trans (sz_clamp m g) (Nat.add_le_add hgS hgL)
        have hfL : LibAccRestrict.lvA (clampV m g) ≤ L := Nat.le_trans (lv_clamp m g) hgL
        have hmz : mzP (clampV m g) + 1 ≤ 2 * (S + L + L + L) :=
          Nat.le_trans (mz_sz _) (Nat.mul_le_mul (Nat.le_refl 2) (Nat.add_le_add hfS hfL))
        have hMf : ModLe Mh (clampV m g) := mods_clamp m Mh g (mods_rs _ _ Mh C hMC)
        have henc := len_encAP m Mh (m + Mh + 5) (Nat.le_refl _) (clampV m g) (varB_clamp m g) hMf []
        ⟨y0, hy, hV, G, hM, hW, A, hA, hAl, clampV m g, hMf, varB_clamp m g, hfS, hfL,
          Nat.le_trans (dp_clamp m g) (Nat.succ_le_succ (Nat.le_trans (dp_rs _ _ C) (Nat.succ_le_succ hd))),
          hmz, Nat.le_trans henc (Nat.le_of_eq (Nat.zero_add _)),
          (tab_clamp m g).trans htab⟩

end LibAccEasyForm

#print axioms LibAccEasyForm.lv_rs
#print axioms LibAccEasyForm.lvL_rs
#print axioms LibAccEasyForm.easy_form
