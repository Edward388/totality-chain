/-
  lang/KummerNoZD — T49 (Kummer step): **K[x]/(x^n − c) has no zero divisors** when K is a field of characteristic p
  with a^Q = a (Q = p^e = nt + 1), n = j' + 2 prime and ω = c^t ≠ 1, ω^n = 1. If ab = 0 with a ≠ 0, then
  e = a^(Q^n − 1) is an idempotent (every u satisfies u^(Q^n) = Φ^n(u) = u) with ea = a, eb = 0; if e ≠ 1,
  lang/IdemAtom3 gives an idempotent orthogonal to its Frobenius conjugates, which lang/TwistBeta rules out.
    instDecV         decidable equality of tuples
    it_eq, phiN_r, phiN_pow, endo, one_ne
    nozd
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TwistFix
import lang.IdemAtom3

namespace KummerNoZD

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius TwistRing TwistFrob TwistPhi TwistIter TwistCoef
  TwistS TwistBeta TwistFix

instance instDecV {R : Type} [DecidableEq R] : ∀ n, DecidableEq (V R n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd R (V R n) _ (instDecV n)

variable {R : Type} (K : CRing R) (m : Nat) (c : R) (t : Nat)

theorem it_eq (u : V R (m + 1)) : ∀ k, IdemAtom1.it (Phi K m c t) k u = phiN K m c t k u
  | 0 => rfl
  | k + 1 => by
    show Phi K m c t (IdemAtom1.it (Phi K m c t) k u) = Phi K m c t (phiN K m c t k u)
    rw [it_eq u k]

theorem phiN_pow (u : V R (m + 1)) : ∀ k, phiN K m c t k u = pw (tring m K c) u (((m + 1) * t + 1) ^ k)
  | 0 => ((tring m K c).one_mul u).symm
  | k + 1 => by
    show pw (tring m K c) (phiN K m c t k u) ((m + 1) * t + 1) = pw (tring m K c) u (((m + 1) * t + 1) ^ k * ((m + 1) * t + 1))
    rw [phiN_pow u k, TwoPower.pwpow]

theorem endo (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (m + 1) * t + 1) :
    IdemAtom1.Endo (tring m K c) (Phi K m c t) where
  hadd := fun a b => by
    unfold Phi
    rw [← hQ]
    exact frob_pk (tring m K c) j hpr (char_T K m c _ hp) a b e
  hmul := fun a b => Frobenius.pw_mul (tring m K c) a b _
  hone := TwoPower.pwone (tring m K c) _

theorem one_ne (h10 : K.one ≠ K.zero) : (tring m K c).one ≠ (tring m K c).zero := fun h => h10 (by
  have h1 := congrArg (fun v => gt K m v (ring m).zero) h
  have e1 : gt K m (tring m K c).one (ring m).zero = K.one := by
    show gt K m (gone K m) (ring m).zero = K.one
    unfold gone
    rw [gt_tb]
    unfold delta
    rw [ite_pos' _ _ rfl]
  have e0 : gt K m (tring m K c).zero (ring m).zero = K.zero := gt_tb K m (fun _ => K.zero) _
  exact e1.symm.trans (h1.trans e0))

variable (j' : Nat)

theorem phiN_r (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (j' + 1 + 1) * t + 1)
    (hferm : ∀ a, pw K a ((j' + 1 + 1) * t + 1) = a) (hwr : pw K (pw K c t) (j' + 1 + 1) = K.one)
    (u : V R (j' + 1 + 1)) : phiN K (j' + 1) c t (j' + 1 + 1) u = u := by
  have hm : 1 < j' + 1 + 1 := Nat.succ_lt_succ (Nat.zero_lt_succ j')
  rw [phiN_gen K (j' + 1) c t j e hpr hp hQ hm hferm u]
  exact (sumK_ext (tring (j' + 1) K c) _ _ (fun a => by
    rw [z_pow K (j' + 1 + 1) (pw K c t) hwr, K.mul_comm, K.one_mul]) _).trans (decompT K (j' + 1) c u).symm

theorem pos_form (hw1 : pw K c t ≠ K.one) : ∃ M, ((j' + 1 + 1) * t + 1) ^ (j' + 1 + 1) = M + 1 + 1 := by
  match t, hw1 with
  | 0, hw1 => exact absurd (rfl : pw K c 0 = K.one) hw1
  | t' + 1, _ =>
    match TwistPhi.pow_succ_ex ((j' + 1 + 1) * (t' + 1)) (j' + 1) with
    | ⟨N, hN⟩ =>
      refine ⟨N * ((j' + 1 + 1) * (t' + 1) + 1) + (j' + 1 + 1) * t' + j' + 1, ?_⟩
      show ((j' + 1 + 1) * (t' + 1) + 1) ^ (j' + 1) * ((j' + 1 + 1) * (t' + 1) + 1) = _
      rw [hN]
      lib_nat

/-- **K[x]/(x^n − c) has no zero divisors.** -/
theorem nozd [DecidableEq R] (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x, x ≠ K.zero → ∃ y, K.mul x y = K.one)
    (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (hQ : (j + 1 + 1) ^ e = (j' + 1 + 1) * t + 1)
    (hferm : ∀ a, pw K a ((j' + 1 + 1) * t + 1) = a)
    (hr : ∀ d, Dv d (j' + 1 + 1) → d = 1 ∨ d = j' + 1 + 1)
    (hwr : pw K (pw K c t) (j' + 1 + 1) = K.one) (hw1 : pw K c t ≠ K.one) :
    NoZD (tring (j' + 1) K c) := fun a b hab => by
  by_cases ha : a = (tring (j' + 1) K c).zero
  · exact Or.inl ha
  · right
    match pos_form K c t j' hw1 with
    | ⟨M, hM⟩ =>
      have haM : pw (tring (j' + 1) K c) a (M + 1 + 1) = a := by
        rw [← hM, ← phiN_pow K (j' + 1) c t a (j' + 1 + 1)]
        exact phiN_r K c t j' j e hpr hp hQ hferm hwr a
      have he : (tring (j' + 1) K c).mul (pw (tring (j' + 1) K c) a (M + 1)) (pw (tring (j' + 1) K c) a (M + 1))
          = pw (tring (j' + 1) K c) a (M + 1) := by
        rw [← TwistRing.pw_add, show M + 1 + (M + 1) = M + (M + 1 + 1) by lib_nat, TwistRing.pw_add, haM]
        rfl
      have hea : (tring (j' + 1) K c).mul (pw (tring (j' + 1) K c) a (M + 1)) a = a := haM
      have heb : (tring (j' + 1) K c).mul (pw (tring (j' + 1) K c) a (M + 1)) b = (tring (j' + 1) K c).zero := by
        show (tring (j' + 1) K c).mul ((tring (j' + 1) K c).mul (pw (tring (j' + 1) K c) a M) a) b = _
        rw [(tring (j' + 1) K c).mul_assoc, hab, DetChain.mul_zero]
      have he0 : pw (tring (j' + 1) K c) a (M + 1) ≠ (tring (j' + 1) K c).zero := fun h => ha (by
        rw [← hea, h, (tring (j' + 1) K c).mul_comm, DetChain.mul_zero])
      by_cases he1 : pw (tring (j' + 1) K c) a (M + 1) = (tring (j' + 1) K c).one
      · rw [← heb, he1, (tring (j' + 1) K c).one_mul]
      · exfalso
        have H := endo K (j' + 1) c t j e hpr hp hQ
        have hper : ∀ x, IdemAtom1.it (Phi K (j' + 1) c t) (j' + 1 + 1) x = x := fun x => by
          rw [it_eq]
          exact phiN_r K c t j' j e hpr hp hQ hferm hwr x
        have hfixid : ∀ f, Phi K (j' + 1) c t f = f → (tring (j' + 1) K c).mul f f = f →
            f = (tring (j' + 1) K c).zero ∨ f = (tring (j' + 1) K c).one := fun f hf hff =>
          idem_fix K j' c t hK j e hpr hp hQ hferm hr hwr hw1 f hf hff
        match IdemAtom3.atom_orth (tring (j' + 1) K c) (Phi K (j' + 1) c t) H (one_ne K (j' + 1) c h10) j' hper hfixid hr
            _ he he0 he1 with
        | ⟨u, hu0, huu, horth⟩ =>
          exact twist_beta K j' c t hK h10 hinv j e hpr hp hQ hferm hr hwr hw1 u huu (fun k hk0 hk => by
            rw [← it_eq]
            exact horth k hk0 hk) hu0

end KummerNoZD

#print axioms KummerNoZD.instDecV
#print axioms KummerNoZD.it_eq
#print axioms KummerNoZD.phiN_pow
#print axioms KummerNoZD.endo
#print axioms KummerNoZD.one_ne
#print axioms KummerNoZD.phiN_r
#print axioms KummerNoZD.pos_form
#print axioms KummerNoZD.nozd
