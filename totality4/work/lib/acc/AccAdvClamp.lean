/-
  lib/acc/AccAdvClamp.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: advice positions can be taken
  below n. filtL n A keeps the entries of A below n (len_filtL, filtL_lt); positions at or beyond the length read false
  in both words (bitAt_ge), so agreement on filtL n A implies agreement on A for words of length n (agree_filt).
  adv_clamp: AdvDetG F t n q K G y0 gives advice A with (|A|+1)·n ≤ |F| and every entry < n. easy_tab_szc is
  easy_tab_sz with this bound on the advice (needed for the length of the L′ input, len_preF).
    filtL, len_filtL, filtL_lt, bitAt_ge, agree_filt, adv_clamp, easy_tab_szc
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLEncF

namespace LibAccAdvClamp
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccEwDegOps
open LibAccAdvice LibAccLChk LibAccEncGBit LibAccRestrict LibAccLBit LibAccLBitAdv LibAccAdvEasy LibAccAmpG
open LibAccTabRestrict LibAccFieldTable LibKumTower LibAccModelTr LibAccHardF LibAccTailCount LibAccToLC
open LibAccSmallBias LibAccEwHit LibAccEwProb LibAccScan LibAccConcatPrefix LibAccConcatHit LibAccPrgNextBit

def filtL (n : Nat) : List Nat → List Nat
  | [] => []
  | a :: A => match Nat.decLt a n with
    | isTrue _ => a :: filtL n A
    | isFalse _ => filtL n A

theorem len_filtL (n : Nat) : ∀ A : List Nat, (filtL n A).length ≤ A.length
  | [] => Nat.le_refl 0
  | a :: A => by
    show (match Nat.decLt a n with | isTrue _ => a :: filtL n A | isFalse _ => filtL n A).length ≤ A.length + 1
    cases Nat.decLt a n with
    | isTrue _ => exact Nat.succ_le_succ (len_filtL n A)
    | isFalse _ => exact Nat.le_succ_of_le (len_filtL n A)

theorem filtL_lt (n : Nat) : ∀ (A : List Nat) (a : Nat), a ∈ filtL n A → a < n
  | [], _, h => nomatch h
  | b :: A, a, h => by
    revert h
    show a ∈ (match Nat.decLt b n with | isTrue _ => b :: filtL n A | isFalse _ => filtL n A) → a < n
    cases Nat.decLt b n with
    | isTrue hb =>
      intro h
      cases h with
      | head => exact hb
      | tail _ h' => exact filtL_lt n A a h'
    | isFalse _ => exact filtL_lt n A a

theorem bitAt_ge : ∀ (l : List Bool) (i : Nat), l.length ≤ i → bitAt l i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => bitAt_ge l i (Nat.le_of_succ_le_succ h)

theorem agree_filt (n : Nat) (y z : List Bool) (hy : y.length = n) (hz : z.length = n) :
    ∀ A : List Nat, agreeOn (filtL n A) y z = true → agreeOn A y z = true
  | [], _ => rfl
  | a :: A, h => by
    revert h
    show agreeOn (match Nat.decLt a n with | isTrue _ => a :: filtL n A | isFalse _ => filtL n A) y z = true →
      (eqbB (bitAt y a) (bitAt z a) && allN (fun i => eqbB (bitAt y i) (bitAt z i)) A) = true
    cases Nat.decLt a n with
    | isTrue _ =>
      intro h
      have hh := andB_true _ _ h
      have hh1 : eqbB (bitAt y a) (bitAt z a) = true := hh.1
      rw [hh1]
      exact agree_filt n y z hy hz A hh.2
    | isFalse ha =>
      intro h
      have hge : n ≤ a := Nat.ge_of_not_lt ha
      rw [bitAt_ge y a (hy ▸ hge), bitAt_ge z a (hz ▸ hge)]
      exact agree_filt n y z hy hz A h

/-- **Advice positions below n.** -/
theorem adv_clamp {R : Type} (F : FFData R) (t n q K : Nat) (G : AF) (y0 : List Bool) (hy : y0.length = n)
    (h : AdvDetG F t n q K G y0) :
    ∃ A : List Nat, (A.length + 1) * n ≤ F.els.length ∧ (∀ a, a ∈ A → a < n) ∧
      ∀ z, z.length = n → K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t z) w)) (cube q) →
        agreeOn A y0 z = true → z = y0 :=
  match h with
  | ⟨A, hA, hu⟩ =>
    ⟨filtL n A, Nat.le_trans (Nat.mul_le_mul (Nat.succ_le_succ (len_filtL n A)) (Nat.le_refl n)) hA, filtL_lt n A,
      fun z hz hK ha => hu z hz hK (agree_filt n y0 z hy hz A ha)⟩

/-- **easy_tab_sz with advice positions below n.** -/
theorem easy_tab_szc {R : Type} (V : List Bool → List Bool → Bool) (F : FFData R) (t m q W Mm K : Nat) (x : List Bool)
    (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t))
    (enc : AF → Nat → List Nat → List Bool → List Bool) (Mh S L d : Nat)
    (hall : ∀ (G : AF) (A : List Nat) (bs : List Bool), ∃ C : AF,
      ModLe Mh C ∧ szA C ≤ S ∧ LibAccRestrict.lvA C ≤ L ∧ dpA C ≤ d ∧
      ∀ j, j < 2 ^ m → evA (asgB (enc G K A bs ++ getW (cube m) j)) C = bitLB F t q G K A bs (2 ^ m) j)
    (h : EasyAdvK V F t (2 ^ m) q W Mm K x) :
    ∃ y0 : List Bool, y0.length = 2 ^ m ∧ V x y0 = true ∧ ∃ G : AF, ModLe Mm G ∧
      3 * szA G + LibAccAFSubst.lvA G ≤ W ∧ ∃ A : List Nat, (A.length + 1) * 2 ^ m ≤ F.els.length ∧
      (∀ a, a ∈ A → a < 2 ^ m) ∧
      ∃ g : AF, ModLe Mh g ∧ szA g ≤ S + L ∧ dpA g ≤ d + 1 ∧ tabA m g = y0 :=
  match h with
  | ⟨y0, hy, hV, G, hM, hW, hK, hD⟩ =>
    match adv_clamp F t (2 ^ m) q K G y0 hy hD with
    | ⟨A, hA, hAl, hu⟩ =>
      match hall G A (advB A y0) with
      | ⟨C, hMC, hS, hL, hd, hC⟩ =>
        ⟨y0, hy, hV, G, hM, hW, A, hA, hAl, rs (enc G K A (advB A y0)).length (enc G K A (advB A y0)) C,
          mods_rs _ _ Mh C hMC,
          Nat.le_trans (sz_rs _ _ C) (Nat.add_le_add hS hL),
          Nat.le_trans (dp_rs _ _ C) (Nat.succ_le_succ hd),
          tab_rs C _ m y0 hy (fun j hj => (hC j hj).trans (bitLB_eq F t q (2 ^ m) hq G K A y0 hy hK hu j))⟩

end LibAccAdvClamp

#print axioms LibAccAdvClamp.len_filtL
#print axioms LibAccAdvClamp.filtL_lt
#print axioms LibAccAdvClamp.bitAt_ge
#print axioms LibAccAdvClamp.agree_filt
#print axioms LibAccAdvClamp.adv_clamp
#print axioms LibAccAdvClamp.easy_tab_szc
