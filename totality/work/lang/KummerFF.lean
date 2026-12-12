/-
  lang/KummerFF — T49 (Kummer step): **F[x]/(x^n − c) as a finite field of the interface, of order |F|^n**, for F a
  finite field of the interface of characteristic p, |F| = p^e = nt + 1 (n = j' + 2 prime), and c with ω = c^t ≠ 1,
  ω^n = 1 (lang/KummerNoZD, lang/KummerInv; MkFF as in lang/GenCubicInst).
    elsV, compV, cardV    the |F|^n tuples, listed once each
    odd_pow               (2a + 1)^n = 2X + 1
    kummer_ff             ∃ G, 2h_G + 1 = |F|^n and p·1 = 0 in G
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.KummerInv
import lang.MkFF
import lang.GenCubicExt

namespace KummerFF

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius TwistRing TwistFrob TwistPhi TwistIter TwistCoef
  TwistS TwistBeta TwistFix KummerNoZD KummerInv

variable {R : Type} [DecidableEq R] (F : FinField.FF R)

def elsV : ∀ n, List (V R n)
  | 0 => [()]
  | n + 1 => CubicInst.prodL (elsV n) F.els

theorem compV : ∀ n, Complete LibInt.intR (elsV F n)
  | 0 => fun z => by
    show LibInt.intR.add (delta LibInt.intR () z) LibInt.intR.zero = LibInt.intR.one
    rfl
  | n + 1 => CubicInst.comp_prodL F.els (elsV F n) F.comp (compV n)

theorem cardV : ∀ n, sumK LibInt.intR (fun _ => (1 : Int)) (elsV F n) = Int.ofNat ((2 * F.h + 1) ^ n)
  | 0 => rfl
  | n + 1 => by
    show sumK LibInt.intR (fun _ => (1 : Int)) (CubicInst.prodL (elsV F n) F.els) = _
    rw [CubicInst.card_prodL F.els (elsV F n) _ _ F.card (cardV n)]
    show Int.ofNat ((2 * F.h + 1) * (2 * F.h + 1) ^ n) = Int.ofNat ((2 * F.h + 1) ^ n * (2 * F.h + 1))
    rw [Nat.mul_comm]

theorem odd_pow (a : Nat) : ∀ n, ∃ X, (2 * a + 1) ^ n = 2 * X + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    match odd_pow a n with
    | ⟨X, hX⟩ =>
      exact ⟨2 * X * a + X + a, by
        show (2 * a + 1) ^ n * (2 * a + 1) = _
        rw [hX]
        lib_nat⟩

/-- **The Kummer extension of degree n.** -/
theorem kummer_ff (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm F.K (j + 1 + 1) F.K.one = F.K.zero) (j' t : Nat) (hQ : (j + 1 + 1) ^ e = (j' + 1 + 1) * t + 1)
    (hq : 2 * F.h + 1 = (j' + 1 + 1) * t + 1)
    (hr : ∀ d, Dv d (j' + 1 + 1) → d = 1 ∨ d = j' + 1 + 1) (c : R)
    (hwr : pw F.K (pw F.K c t) (j' + 1 + 1) = F.K.one) (hw1 : pw F.K c t ≠ F.K.one) :
    ∃ G : FinField.FF (V R (j' + 1 + 1)), 2 * G.h + 1 = (2 * F.h + 1) ^ (j' + 1 + 1) ∧
      nsm G.K (j + 1 + 1) G.K.one = G.K.zero := by
  have h10 : F.K.one ≠ F.K.zero := fun e => F.ne_pm (by
    rw [e]
    show F.K.neg F.K.zero = F.K.zero
    lib_ring)
  have hferm : ∀ a, pw F.K a ((j' + 1 + 1) * t + 1) = a := fun a => by
    rw [← hq]
    exact GenCubicExt.fermat_q F a
  have hE := nozd F.K c t j' F.nozd h10 F.inv j e hpr hp hQ hferm hr hwr hw1
  match GenCubicExt.h_succ F, odd_pow F.h (j' + 1) with
  | ⟨a', ha'⟩, ⟨X, hX⟩ =>
    have hk : (2 * F.h + 1) ^ (j' + 1 + 1) = 2 * ((2 * X * (a' + 1) + X + a') + 1) + 1 := by
      show (2 * F.h + 1) ^ (j' + 1) * (2 * F.h + 1) = _
      rw [hX, ha']
      lib_nat
    have card : sumK LibInt.intR (fun _ => (1 : Int)) (elsV F (j' + 1 + 1))
        = Int.ofNat (2 * ((2 * X * (a' + 1) + X + a') + 1) + 1) := by
      rw [cardV, hk]
    have e1 : gt F.K (j' + 1) (tring (j' + 1) F.K c).one (ring (j' + 1)).zero = F.K.one := by
      show gt F.K (j' + 1) (gone F.K (j' + 1)) (ring (j' + 1)).zero = F.K.one
      unfold gone
      rw [gt_tb]
      unfold delta
      rw [ite_pos' _ _ rfl]
    have hne1 : (tring (j' + 1) F.K c).neg (tring (j' + 1) F.K c).one ≠ (tring (j' + 1) F.K c).one := fun h => F.ne_pm (by
      have h1 := congrArg (fun v => gt F.K (j' + 1) v (ring (j' + 1)).zero) h
      have e2 : gt F.K (j' + 1) ((tring (j' + 1) F.K c).neg (tring (j' + 1) F.K c).one) (ring (j' + 1)).zero
          = F.K.neg (gt F.K (j' + 1) (tring (j' + 1) F.K c).one (ring (j' + 1)).zero) :=
        gt_tb F.K (j' + 1) (fun x => F.K.neg (gt F.K (j' + 1) (tring (j' + 1) F.K c).one x)) _
      calc F.K.neg F.K.one = F.K.neg (gt F.K (j' + 1) (tring (j' + 1) F.K c).one (ring (j' + 1)).zero) := by rw [e1]
        _ = gt F.K (j' + 1) ((tring (j' + 1) F.K c).neg (tring (j' + 1) F.K c).one) (ring (j' + 1)).zero := e2.symm
        _ = gt F.K (j' + 1) (tring (j' + 1) F.K c).one (ring (j' + 1)).zero := h1
        _ = F.K.one := e1)
    have hfermE : ∀ x, x ≠ (tring (j' + 1) F.K c).zero →
        pw (tring (j' + 1) F.K c) x (2 * ((2 * X * (a' + 1) + X + a') + 1)) = (tring (j' + 1) F.K c).one := fun x hx => by
      have hc : ∀ z, FinList.cnt z (elsV F (j' + 1 + 1)) = 1 := fun z =>
        Int.ofNat.inj ((FinList.cnt_int z _).symm.trans (compV F (j' + 1 + 1) z))
      have hl := FinList.len_nzL (tring (j' + 1) F.K c).zero (elsV F (j' + 1 + 1))
      have hlen : (elsV F (j' + 1 + 1)).length = 2 * ((2 * X * (a' + 1) + X + a') + 1) + 1 :=
        Int.ofNat.inj ((FinList.len_int _).symm.trans card)
      rw [hc, hlen] at hl
      rw [← Nat.succ.inj hl]
      apply FiniteField.unit_pow (tring (j' + 1) F.K c) hE (inv F.K j' c t F.iv)
        (fun y hy => inv_spec F.K j' c t F.nozd h10 F.inv F.iv F.iv_mul j e hpr hp hQ hferm hr hwr hw1 y hy)
      · intro z
        rw [QuadExt.cnt_eq, QuadExt.cnt_nzL]
        by_cases ez : z = (tring (j' + 1) F.K c).zero
        · rw [ite_pos' _ _ ez, ite_pos' _ _ ez]
        · rw [ite_neg' _ _ ez, ite_neg' _ _ ez, hc]
      · intro z hz ez
        rw [QuadExt.cnt_eq, QuadExt.cnt_nzL, ite_pos' _ _ ez] at hz
        exact Nat.lt_irrefl 0 hz
      · exact one_ne F.K (j' + 1) c h10
      · exact hx
    refine ⟨MkFF.mkFF (tring (j' + 1) F.K c) hE (elsV F (j' + 1 + 1)) (compV F (j' + 1 + 1)) (2 * X * (a' + 1) + X + a')
      card hne1 hfermE, hk.symm, char_T F.K (j' + 1) c _ hp⟩

end KummerFF

#print axioms KummerFF.elsV
#print axioms KummerFF.compV
#print axioms KummerFF.cardV
#print axioms KummerFF.odd_pow
#print axioms KummerFF.kummer_ff
