/-
  lib/AConvRam.lean — T46 shared library (G2639, for agent1 (Sym^n, Rankin–Selberg) / agent2):
    pow_le_pow_l    a ≤ b ⇒ a^r ≤ b^r
    conv_pp         |f(p^i)|² ≤ ((i+1)^r)² (p^i)^a,  |g(p^j)|² ≤ ((j+1)^s)² (p^j)^a
                      ⇒ |(f ⋆ g)(p^m)|² ≤ ((m+1)^{r+s+1})² (p^m)^a
    ramR            G(n) = (|τ(n)|^R)² n^a, multiplicative, G(p^m) = ((m+1)^R)² (p^m)^a
    conv_ram        f, g multiplicative with those prime power bounds at every prime
                      ⇒ |(f ⋆ g)(n)|² ≤ (|τ(n)|^{r+s+1})² n^a  for all n > 0
    mult_ram        the same domination for a single multiplicative f (exponent R)
  One frame for the Sym², Sym³ and Rankin–Selberg size bounds.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym3Ram

namespace LibAConvRam
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow LibARamanujan LibARamGlobal LibARamGen LibASym2Ram LibASym3Ram

theorem pow_le_pow_l {a b : Nat} (h : a ≤ b) : ∀ r, a ^ r ≤ b ^ r
  | 0 => Nat.le_refl 1
  | r + 1 => Nat.mul_le_mul (pow_le_pow_l h r) h

def ramR (R w : Nat) (n : Nat) : Nat := (tau n).natAbs ^ R * (tau n).natAbs ^ R * n ^ w

theorem ramR_mult (R w : Nat) : NMult (ramR R w) := fun a b ha hb hc => by
  unfold ramR
  rw [tau_mult a b ha hb hc]
  show (tau a * tau b).natAbs ^ R * (tau a * tau b).natAbs ^ R * (a * b) ^ w = _
  rw [natAbs_mul, mul_pow', mul_pow']
  generalize (tau a).natAbs ^ R = A; generalize (tau b).natAbs ^ R = B; generalize a ^ w = X; generalize b ^ w = Y
  lib_nat

theorem ramR_pow (R w : Nat) {p : Nat} (hp : LibPrimePow.Prime p) (m : Nat) :
    ramR R w (p ^ m) = (m + 1) ^ R * (m + 1) ^ R * (p ^ m) ^ w := by
  unfold ramR; rw [tau_pow hp m]; rfl

/-- **Convolution bound at a prime power.** -/
theorem conv_pp (f g : Nat → Int) (r s w : Nat) {p : Nat} (hpP : LibPrimePow.Prime p)
    (hf : ∀ i, (f (p ^ i)).natAbs * (f (p ^ i)).natAbs ≤ (i + 1) ^ r * (i + 1) ^ r * (p ^ i) ^ w)
    (hg : ∀ j, (g (p ^ j)).natAbs * (g (p ^ j)).natAbs ≤ (j + 1) ^ s * (j + 1) ^ s * (p ^ j) ^ w) (m : Nat) :
    (dconv intR f g (p ^ m)).natAbs * (dconv intR f g (p ^ m)).natAbs ≤
      (m + 1) ^ (r + s + 1) * (m + 1) ^ (r + s + 1) * (p ^ m) ^ w := by
  have e1 : dconv intR f g (p ^ m) = cv intR (fun i => f (p ^ i)) (fun j => g (p ^ j)) m := by
    rw [dconv_pow intR hpP]
  rw [e1]
  have ha := cv_abs m (fun i => f (p ^ i)) (fun j => g (p ^ j))
  refine Nat.le_trans (Nat.mul_le_mul ha ha) ?_
  have hR : (m + 1) ^ (r + s + 1) = (m + 1) * ((m + 1) ^ r * (m + 1) ^ s) := by
    rw [show (m + 1) ^ (r + s + 1) = (m + 1) ^ (r + s) * (m + 1) from rfl, LibASym3Ram.pw_add]
    generalize (m + 1) ^ r = X; generalize (m + 1) ^ s = Y; generalize m + 1 = Z; lib_nat
  rw [hR]
  apply cvA_sq ((m + 1) ^ r * (m + 1) ^ s) ((p ^ m) ^ w) m
  intro i j hij
  have hi : i + 1 ≤ m + 1 := Nat.succ_le_succ (by rw [← hij]; exact Nat.le_add_right i j)
  have hj : j + 1 ≤ m + 1 := Nat.succ_le_succ (by rw [← hij]; exact Nat.le_add_left j i)
  have bf : (f (p ^ i)).natAbs * (f (p ^ i)).natAbs ≤ (m + 1) ^ r * (m + 1) ^ r * (p ^ i) ^ w :=
    Nat.le_trans (hf i) (Nat.mul_le_mul_right _ (Nat.mul_le_mul (pow_le_pow_l hi r) (pow_le_pow_l hi r)))
  have bg : (g (p ^ j)).natAbs * (g (p ^ j)).natAbs ≤ (m + 1) ^ s * (m + 1) ^ s * (p ^ j) ^ w :=
    Nat.le_trans (hg j) (Nat.mul_le_mul_right _ (Nat.mul_le_mul (pow_le_pow_l hj s) (pow_le_pow_l hj s)))
  have hpw : (p ^ m) ^ w = (p ^ i) ^ w * (p ^ j) ^ w := by rw [← hij, LibASym3Ram.pw_add, mul_pow']
  rw [hpw]
  have hh := Nat.mul_le_mul bf bg
  generalize (f (p ^ i)).natAbs = A at hh ⊢
  generalize (g (p ^ j)).natAbs = C at hh ⊢
  generalize (m + 1) ^ r = X at hh ⊢
  generalize (m + 1) ^ s = Y at hh ⊢
  generalize (p ^ i) ^ w = U at hh ⊢
  generalize (p ^ j) ^ w = W at hh ⊢
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hh (Nat.le_of_eq ?_))
  · lib_nat
  · lib_nat

/-- **Ramanujan domination for one multiplicative sequence.** -/
theorem mult_ram (h : Nat → Int) (R w : Nat) (hM : Mult intR h)
    (hpp : ∀ p m, LibPrimePow.Prime p → (h (p ^ m)).natAbs * (h (p ^ m)).natAbs ≤ (m + 1) ^ R * (m + 1) ^ R * (p ^ m) ^ w) :
    ∀ n, 0 < n → (h n).natAbs * (h n).natAbs ≤ (tau n).natAbs ^ R * (tau n).natAbs ^ R * n ^ w := fun n hn0 =>
  mult_dom (fun n => (h n).natAbs * (h n).natAbs) (ramR R w)
    (fun x y hx hy hc => by
      show (h (x * y)).natAbs * (h (x * y)).natAbs = (h x).natAbs * (h x).natAbs * ((h y).natAbs * (h y).natAbs)
      rw [hM x y hx hy hc]
      show (h x * h y).natAbs * (h x * h y).natAbs = _
      rw [natAbs_mul]
      generalize (h x).natAbs = A; generalize (h y).natAbs = B; lib_nat)
    (ramR_mult R w)
    (by
      have h1 := hpp 2 0 LibMultUnique.prime2
      have hG := ramR_pow R w LibMultUnique.prime2 0
      rw [Nat.pow_zero] at h1 hG
      show (h 1).natAbs * (h 1).natAbs ≤ ramR R w 1
      rw [hG]; exact h1)
    (fun p j hpP => by
      have h1 := hpp p (j + 1) hpP
      show _ ≤ ramR R w _
      rw [ramR_pow R w hpP]; exact h1) n n (Nat.le_refl n) hn0

/-- **Ramanujan domination for a Dirichlet convolution.** -/
theorem conv_ram (f g : Nat → Int) (r s w : Nat) (hfM : Mult intR f) (hgM : Mult intR g)
    (hf : ∀ p i, LibPrimePow.Prime p → (f (p ^ i)).natAbs * (f (p ^ i)).natAbs ≤ (i + 1) ^ r * (i + 1) ^ r * (p ^ i) ^ w)
    (hg : ∀ p j, LibPrimePow.Prime p → (g (p ^ j)).natAbs * (g (p ^ j)).natAbs ≤ (j + 1) ^ s * (j + 1) ^ s * (p ^ j) ^ w) :
    ∀ n, 0 < n → (dconv intR f g n).natAbs * (dconv intR f g n).natAbs ≤
      (tau n).natAbs ^ (r + s + 1) * (tau n).natAbs ^ (r + s + 1) * n ^ w :=
  mult_ram (dconv intR f g) (r + s + 1) w (fun a b ha hb hc => dconv_mult intR f g hfM hgM a b ha hb hc)
    (fun p m hpP => conv_pp f g r s w hpP (fun i => hf p i hpP) (fun j => hg p j hpP) m)

end LibAConvRam

#print axioms LibAConvRam.pow_le_pow_l
#print axioms LibAConvRam.ramR_mult
#print axioms LibAConvRam.ramR_pow
#print axioms LibAConvRam.conv_pp
#print axioms LibAConvRam.mult_ram
#print axioms LibAConvRam.conv_ram
