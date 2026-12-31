/-
  lib/DualNum.lean — T46 shared library (G1084): dual numbers R[ε]/(ε²) as the truncated ring TP R 1.

    eps            ε = X¹ in TP R 1, eps_sq : ε·ε = 0
    dn a b         a + bε
    dn_add, dn_neg, dn_mul (dn a b · dn c d = dn (ac) (ad + bc)), dn_one, dn_zero, dn_sum
    dn_pw          (s + sε)^m = s^m + m·s^m·ε;  dn_pw_gen  (s + s e ε)^m = s^m + m s^m e ε
    eps_eq, eps_dn (ε·(a + bε) = aε), dn_iota (scalars), dn_prodF (finite products, ε-part dsnd)
    dn_fst, dn_snd, dn_inj    coefficients; dn a b = dn c d → a = c ∧ b = d
  Used to take ε-coefficients (formal derivatives) of finite product identities without derivatives.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QPoch
import lib.LinCombZ
import lib.JTPFinite

namespace LibDualNum
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibQPoch LibCvAlg LibJTPFinite

variable {R : Type} (K : CRing R)

def eps : TP R 1 := pw (tpR K 1) (X K 1) 1

def dn (a b : R) : TP R 1 := (tpR K 1).add (iota K 1 a) ((tpR K 1).mul (iota K 1 b) (eps K))

theorem eps_sq : (tpR K 1).mul (eps K) (eps K) = (tpR K 1).zero := by
  have h := X_pow_high K 1 2 (by decide)
  have e : (tpR K 1).mul (eps K) (eps K) = pw (tpR K 1) (X K 1) 2 := by
    show (tpR K 1).mul ((tpR K 1).mul (tpR K 1).one (X K 1)) ((tpR K 1).mul (tpR K 1).one (X K 1))
      = (tpR K 1).mul ((tpR K 1).mul (tpR K 1).one (X K 1)) (X K 1)
    lib_ring
  rw [e, h]

theorem dn_fst (a b : R) : coeff K 1 (dn K a b) 0 = a := by
  unfold dn
  rw [coeff_add K 1 _ _ 0 (Nat.zero_le 1), coeff_iota_mul K 1 b _ 0 (Nat.zero_le 1), eps, coeff_X_pow K 1 1 0 (Nat.zero_le 1)]
  show K.add (coeff K 1 (build 1 (dl K a)) 0) (K.mul b K.zero) = a
  rw [coeff_build K 1 _ 0 (Nat.zero_le 1)]
  show K.add a (K.mul b K.zero) = a
  lib_ring

theorem dn_snd (a b : R) : coeff K 1 (dn K a b) 1 = b := by
  unfold dn
  rw [coeff_add K 1 _ _ 1 (Nat.le_refl 1), coeff_iota_mul K 1 b _ 1 (Nat.le_refl 1), eps, coeff_X_pow K 1 1 1 (Nat.le_refl 1)]
  show K.add (coeff K 1 (build 1 (dl K a)) 1) (K.mul b K.one) = b
  rw [coeff_build K 1 _ 1 (Nat.le_refl 1)]
  show K.add K.zero (K.mul b K.one) = b
  lib_ring

theorem dn_inj (a b c d : R) (h : dn K a b = dn K c d) : a = c ∧ b = d := by
  constructor
  · have h0 := congrArg (fun A => coeff K 1 A 0) h
    exact (dn_fst K a b).symm.trans (h0.trans (dn_fst K c d))
  · have h1 := congrArg (fun A => coeff K 1 A 1) h
    exact (dn_snd K a b).symm.trans (h1.trans (dn_snd K c d))

theorem dn_add (a b c d : R) : (tpR K 1).add (dn K a b) (dn K c d) = dn K (K.add a c) (K.add b d) := by
  unfold dn
  rw [iota_add, iota_add]
  lib_ring

theorem dn_neg (a b : R) : (tpR K 1).neg (dn K a b) = dn K (K.neg a) (K.neg b) := by
  unfold dn
  rw [iota_neg, iota_neg]
  lib_ring

theorem dn_mul (a b c d : R) :
    (tpR K 1).mul (dn K a b) (dn K c d) = dn K (K.mul a c) (K.add (K.mul a d) (K.mul b c)) := by
  unfold dn
  rw [iota_mul, iota_add, iota_mul, iota_mul]
  have h := eps_sq K
  lib_lcz (tpR K 1) [h] [(tpR K 1).mul (iota K 1 b) (iota K 1 d)]

theorem dn_one : (tpR K 1).one = dn K K.one K.zero := by
  unfold dn
  rw [iota_zero, iota_one]
  lib_ring

theorem dn_zero : (tpR K 1).zero = dn K K.zero K.zero := by
  unfold dn
  rw [iota_zero]
  lib_ring

theorem dn_sum {A : Type} (f g : A → R) : ∀ l : List A,
    sum (toSemi (tpR K 1)) (fun x => dn K (f x) (g x)) l = dn K (sum (toSemi K) f l) (sum (toSemi K) g l)
  | [] => dn_zero K
  | x :: l => by
    show (tpR K 1).add (dn K (f x) (g x)) (sum (toSemi (tpR K 1)) (fun x => dn K (f x) (g x)) l)
      = dn K (K.add (f x) (sum (toSemi K) f l)) (K.add (g x) (sum (toSemi K) g l))
    rw [dn_sum f g l, dn_add]

theorem dn_pw (s : R) : ∀ m, pw (tpR K 1) (dn K s s) m = dn K (pw K s m) (K.mul (castN K m) (pw K s m))
  | 0 => by
    show (tpR K 1).one = dn K K.one (K.mul K.zero K.one)
    rw [show K.mul K.zero K.one = K.zero by lib_ring]
    exact dn_one K
  | m + 1 => by
    show (tpR K 1).mul (pw (tpR K 1) (dn K s s) m) (dn K s s) = dn K (K.mul (pw K s m) s) (K.mul (K.add K.one (castN K m)) (K.mul (pw K s m) s))
    rw [dn_pw s m, dn_mul]
    rw [show K.add (K.mul (pw K s m) s) (K.mul (K.mul (castN K m) (pw K s m)) s)
        = K.mul (K.add K.one (castN K m)) (K.mul (pw K s m) s) by lib_ring]

theorem dn_pw_gen (s e : R) : ∀ m, pw (tpR K 1) (dn K s (K.mul s e)) m = dn K (pw K s m) (K.mul (castN K m) (K.mul (pw K s m) e))
  | 0 => by
    show (tpR K 1).one = dn K K.one (K.mul K.zero (K.mul K.one e))
    rw [show K.mul K.zero (K.mul K.one e) = K.zero by lib_ring]
    exact dn_one K
  | m + 1 => by
    show (tpR K 1).mul (pw (tpR K 1) (dn K s (K.mul s e)) m) (dn K s (K.mul s e))
      = dn K (K.mul (pw K s m) s) (K.mul (K.add K.one (castN K m)) (K.mul (K.mul (pw K s m) s) e))
    rw [dn_pw_gen s e m, dn_mul]
    rw [show K.add (K.mul (pw K s m) (K.mul s e)) (K.mul (K.mul (castN K m) (K.mul (pw K s m) e)) s)
        = K.mul (K.add K.one (castN K m)) (K.mul (K.mul (pw K s m) s) e) by lib_ring]

theorem eps_eq : eps K = dn K K.zero K.one := by
  unfold dn
  rw [iota_zero, iota_one]
  lib_ring

theorem dn_iota (c a b : R) : (tpR K 1).mul (iota K 1 c) (dn K a b) = dn K (K.mul c a) (K.mul c b) := by
  unfold dn
  rw [iota_mul, iota_mul]
  lib_ring

theorem eps_dn (a b : R) : (tpR K 1).mul (eps K) (dn K a b) = dn K K.zero a := by
  rw [eps_eq, dn_mul]
  rw [show K.mul K.zero a = K.zero by lib_ring, show K.add (K.mul K.zero b) (K.mul K.one a) = a by lib_ring]

/-- ε-part of a product of dual numbers. -/
def dsnd (f g : Nat → R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (K.mul (prodF K f m) (g m)) (K.mul (dsnd f g m) (f m))

theorem dn_prodF (f g : Nat → R) : ∀ m, prodF (tpR K 1) (fun i => dn K (f i) (g i)) m = dn K (prodF K f m) (dsnd K f g m)
  | 0 => by
    show (tpR K 1).one = dn K K.one K.zero
    exact dn_one K
  | m + 1 => by
    show (tpR K 1).mul (prodF (tpR K 1) (fun i => dn K (f i) (g i)) m) (dn K (f m) (g m))
      = dn K (K.mul (prodF K f m) (f m)) (K.add (K.mul (prodF K f m) (g m)) (K.mul (dsnd K f g m) (f m)))
    rw [dn_prodF f g m, dn_mul]

end LibDualNum

#print axioms LibDualNum.dn_inj
#print axioms LibDualNum.dn_mul
#print axioms LibDualNum.dn_sum
#print axioms LibDualNum.dn_pw
#print axioms LibDualNum.dn_pw_gen
#print axioms LibDualNum.eps_dn
#print axioms LibDualNum.dn_iota
#print axioms LibDualNum.dn_prodF

#print axioms LibDualNum.eps_sq
#print axioms LibDualNum.dn_fst
#print axioms LibDualNum.dn_snd
#print axioms LibDualNum.dn_add
#print axioms LibDualNum.dn_neg
#print axioms LibDualNum.dn_one
#print axioms LibDualNum.dn_zero
#print axioms LibDualNum.eps_eq
