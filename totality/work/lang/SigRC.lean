/-
  lang/SigRC — T51 / G4 (b1) at all n, the assembly **σ = R * C away from 11**: for every n ≥ 1 with 11 ∤ n,
    σ(n) = Σ_{d e = n} R(d) C(e),
  R(d) = number of primary α ∈ ℤ[θ] of norm d (lang/RMult11.Rg), C(e) = #{(a, b) mod e : a² + ab + 3b² ≡ −1}.
    Cn        C as a function of the modulus (Cn (k + 1) = CMult.C k), multiplicative (CMult.c_mult)
    cn_pp     Cn(p^j) = Cc p χ(p) j at every prime p ≠ 11 (lang/CPow, lang/C2Pow, lang/ChiBridge)
    agree     σ(p^v) = (Rg * Cn)(p^v)   (lang/SigPP, lang/PPDiv, lang/DpWl, lang/RgPPAll, lang/PPConv.conv)
    sig_rc    the statement, by lang/MultExt.mult_ext applied to σ·ι and (Rg * Cn)·ι, ι = [11 ∤ n] (lang/MultInd11)
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.CPow
import lang.C2Pow
import lang.ChiBridge
import lang.RgPPAll
import lang.SigPP
import lang.DpWl
import lang.MultExt
import lang.MultInd11
import lang.SigmaMult
import lib.IntRing
import lib.RingTac

namespace SigRC

open FTAChain DetChain YMChain FiniteRecChain ZMod CMInert QChar

local notation "Z" => LibInt.intR

/-- C as a function of the modulus. -/
def Cn : Nat → Int
  | 0 => 0
  | k + 1 => CMult.C k

theorem cn_mult : ConvMult.Mult Cn := fun a b ha hb hc => by
  cases a with
  | zero => exact absurd ha (Nat.lt_irrefl 0)
  | succ m =>
    cases b with
    | zero => exact absurd hb (Nat.lt_irrefl 0)
    | succ n =>
      show CMult.C ((m + 1) * n + m) = (Z).mul (CMult.C m) (CMult.C n)
      exact CMult.c_mult m n _ rfl hc

theorem ndv11 (r : Nat) (h11 : ¬ md 10 (2 * r + 1 + 1 + 1) = 0) : ¬ Dv (2 * r + 1 + 1 + 1) 11 := fun h => by
  rcases Sq11.prime11 _ h with e | e
  · exact Nat.noConfusion (Nat.succ.inj e)
  · exact h11 (by rw [e]; rfl)

theorem eleven_ne (r : Nat) (h11 : ¬ md 10 (2 * r + 1 + 1 + 1) = 0) :
    CountP.eleven r ≠ (ring (2 * r + 1 + 1)).zero := fun e => by
  rw [ChiBridge.eleven_eq] at e
  have hv := congrArg Subtype.val e
  rw [Sq11.mk_v, Sq11.zero_v] at hv
  exact ndv11 r h11 (md_zero_dv (2 * r + 1 + 1) 11 hv)

theorem E_pow (r : Nat) : ∀ j, CPow.E r j + 1 = (2 * r + 1 + 1 + 1) ^ (j + 1)
  | 0 => by
    show 2 * r + 1 + 1 + 1 = (2 * r + 1 + 1 + 1) ^ 0 * (2 * r + 1 + 1 + 1)
    exact (Nat.one_mul _).symm
  | j + 1 => (CPow.E_succ r j).trans (by rw [E_pow r j]; exact nmul_comm _ _)

theorem F_pow : ∀ j, C2Pow.F j + 1 = (0 + 1 + 1) ^ (j + 1)
  | 0 => rfl
  | j + 1 => (C2Pow.F_succ j).trans (by rw [F_pow j]; exact nmul_comm _ _)

theorem cn_odd (r : Nat) (hq : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1)
    (h11 : ¬ md 10 (2 * r + 1 + 1 + 1) = 0) : ∀ j,
    Cn ((2 * r + 1 + 1 + 1) ^ j) = PPConv.Cc (Int.ofNat (2 * r + 1 + 1 + 1)) (RgPPAll.chi11 (2 * r + 1 + 1 + 1)) j
  | 0 => rfl
  | j + 1 => by
    rw [← E_pow r j]
    show CMult.C (CPow.E r j) = _
    rw [CPow.c_pow r hq (ndv11 r h11) (eleven_ne r h11) j, ChiBridge.chi_bridge r hq h11]
    rfl

theorem chi_two : RgPPAll.chi11 (0 + 1 + 1) = -1 := ite_neg' _ _ (Dich11.not_res (0 + 1 + 1) (Or.inl rfl))

theorem cn_two : ∀ j, Cn ((0 + 1 + 1) ^ j) = PPConv.Cc (Int.ofNat (0 + 1 + 1)) (RgPPAll.chi11 (0 + 1 + 1)) j
  | 0 => rfl
  | j + 1 => by
    rw [← F_pow j, chi_two]
    exact C2Pow.c_two_pow j

theorem even_np (k : Nat) (hp : ∀ d, Dv d (2 * (k + 1) + 1 + 1) → d = 1 ∨ d = 2 * (k + 1) + 1 + 1) : False := by
  rcases hp 2 ⟨k + 1 + 1, by lib_nat⟩ with e | e
  · exact Nat.noConfusion (Nat.succ.inj e)
  · exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e)).symm

theorem cn_pp (l : Nat) (hp : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (h11 : ¬ md 10 (l + 1 + 1) = 0) :
    ∀ j, Cn ((l + 1 + 1) ^ j) = PPConv.Cc (Int.ofNat (l + 1 + 1)) (RgPPAll.chi11 (l + 1 + 1)) j := by
  rcases RgPP.par l with ⟨k, hk | hk⟩
  · subst hk
    cases k with
    | zero => exact cn_two
    | succ k => exact (even_np k hp).elim
  · subst hk
    exact cn_odd k hp h11

theorem agree (l : Nat) (hp : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (h11 : ¬ md 10 (l + 1 + 1) = 0) (v : Nat) :
    SigmaMult.sig ((l + 1 + 1) ^ v) = ConvMult.cv RMult11.Rg Cn ((l + 1 + 1) ^ v) := by
  rw [SigPP.sig_pp l v hp, PPDiv.pp_div RMult11.Rg Cn l v hp]
  refine Eq.trans ?_ (DpWl.dp_wl (fun ij => (Z).mul (RMult11.Rg ((l + 1 + 1) ^ ij.1)) (Cn ((l + 1 + 1) ^ ij.2))) v).symm
  refine Eq.trans (PPConv.conv (Int.ofNat (l + 1 + 1)) (RgPPAll.chi11 (l + 1 + 1)) v).1.symm ?_
  show sumK Z (fun y => PPConv.Rr (RgPPAll.chi11 (l + 1 + 1)) y.1
      * PPConv.Cc (Int.ofNat (l + 1 + 1)) (RgPPAll.chi11 (l + 1 + 1)) y.2) (HeckePrime.Wl v) = _
  exact sumK_ext Z _ _ (fun y => by
    show PPConv.Rr (RgPPAll.chi11 (l + 1 + 1)) y.1 * PPConv.Cc (Int.ofNat (l + 1 + 1)) (RgPPAll.chi11 (l + 1 + 1)) y.2
      = (Z).mul (RMult11.Rg ((l + 1 + 1) ^ y.1)) (Cn ((l + 1 + 1) ^ y.2))
    rw [RgPPAll.rg_pp l hp h11 y.1, cn_pp l hp h11 y.2]
    rfl) _

theorem agree_one : SigmaMult.sig 1 = ConvMult.cv RMult11.Rg Cn 1 :=
  agree 0 StrongMult1.two_prime (fun e => Nat.noConfusion e) 0

theorem mul_one' (x : Int) : (Z).mul x (Z).one = x := by
  show x * 1 = x
  lib_int

theorem sig_rc (n : Nat) (hn : 1 ≤ n) (h11 : ¬ md 10 n = 0) :
    SigmaMult.sig n = ConvMult.cv RMult11.Rg Cn n := by
  have hf : ConvMult.Mult (fun n => (Z).mul (SigmaMult.sig n) (MultInd11.iota n)) :=
    MultInd11.mul_mult _ _ (fun a b ha hb hc => SigmaMult.sig_mult a b ha hb hc) MultInd11.iota_mult
  have hg : ConvMult.Mult (fun n => (Z).mul (ConvMult.cv RMult11.Rg Cn n) (MultInd11.iota n)) :=
    MultInd11.mul_mult _ _ (fun a b ha hb hc => ConvMult.conv_mult RMult11.Rg Cn RMult11.rg_mult cn_mult a b ha hb hc)
      MultInd11.iota_mult
  have hpp : ∀ l v, (∀ e, Dv e (l + 1 + 1) → e = 1 ∨ e = l + 1 + 1) →
      (Z).mul (SigmaMult.sig ((l + 1 + 1) ^ v)) (MultInd11.iota ((l + 1 + 1) ^ v))
        = (Z).mul (ConvMult.cv RMult11.Rg Cn ((l + 1 + 1) ^ v)) (MultInd11.iota ((l + 1 + 1) ^ v)) := by
    intro l v hp
    by_cases h0 : md 10 (l + 1 + 1) = 0
    · cases v with
      | zero =>
        show (Z).mul (SigmaMult.sig 1) (MultInd11.iota 1) = (Z).mul (ConvMult.cv RMult11.Rg Cn 1) (MultInd11.iota 1)
        rw [agree_one]
      | succ v =>
        have hz : md 10 ((l + 1 + 1) ^ (v + 1)) = 0 :=
          dv_md_zero 10 _ (dv_trans _ (l + 1 + 1) _ (md_zero_dv 10 _ h0) ⟨(l + 1 + 1) ^ v, rfl⟩)
        have hi : MultInd11.iota ((l + 1 + 1) ^ (v + 1)) = (Z).zero := ite_pos' _ _ hz
        rw [hi, DetChain.mul_zero Z, DetChain.mul_zero Z]
    · rw [agree l hp h0 v]
  have e := MultExt.mult_ext _ _ hf hg (hpp 0 0 StrongMult1.two_prime) hpp n n (Nat.le_refl n) hn
  have hi : MultInd11.iota n = (Z).one := ite_neg' _ _ h11
  have e' : (Z).mul (SigmaMult.sig n) (MultInd11.iota n) = (Z).mul (ConvMult.cv RMult11.Rg Cn n) (MultInd11.iota n) := e
  rw [hi, mul_one', mul_one'] at e'
  exact e'

end SigRC

#print axioms SigRC.Cn
#print axioms SigRC.cn_mult
#print axioms SigRC.ndv11
#print axioms SigRC.eleven_ne
#print axioms SigRC.E_pow
#print axioms SigRC.F_pow
#print axioms SigRC.cn_odd
#print axioms SigRC.chi_two
#print axioms SigRC.cn_two
#print axioms SigRC.even_np
#print axioms SigRC.cn_pp
#print axioms SigRC.agree
#print axioms SigRC.agree_one
#print axioms SigRC.mul_one'
#print axioms SigRC.sig_rc
