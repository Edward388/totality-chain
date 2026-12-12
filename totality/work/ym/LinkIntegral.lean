/-
  ym/LinkIntegral — T45, cycle 7 (S2b for G = ℤ₂): link integration kills open polymers.

  Configurations of L links with values ±1 are Bool lists of length L (bools L, 2^L of them).
    sum_prod_factor   Σ_c Π_l f_l(c_l) = Π_l (f_l(true) + f_l(false))      (sum over a product space)
    sgnpow_sum        Σ_{u = ±1} u^n = 1 + (−1)^n, which is 0 for odd n
    open_vanishes     if some link occurs an odd number of times, Σ_c Π_l u_l^(n_l) = 0
  A polymer S contributes Π_{p ∈ S} U_p; the multiplicity of link l is the number of plaquettes of S
  containing it. So after integration only polymers in which every link has even multiplicity — closed
  surfaces mod 2 — survive (checked on the 2 × 2 torus in cycle 6). For non-abelian G the same step
  needs character orthogonality.

  Lean 4 core only, proofs by hand, no axioms.
-/
import YMChain

namespace LinkIntegral

open YMChain

variable {R : Type} (K : DetChain.CRing R)

def bools : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bools n).map (List.cons true) ++ (bools n).map (List.cons false)

/-- `Π_i f_i(c_i)`. -/
def prodF : List (Bool → R) → List Bool → R
  | [], _ => K.one
  | _ :: _, [] => K.one
  | f :: fs, b :: c => K.mul (f b) (prodF fs c)

def prodSum : List (Bool → R) → R
  | [] => K.one
  | f :: fs => K.mul (K.add (f true) (f false)) (prodSum fs)

theorem sumK_app' {A : Type} (f : A → R) : ∀ l m : List A, sumK K f (l ++ m) = K.add (sumK K f l) (sumK K f m)
  | [], m => (K.zero_add _).symm
  | a :: l, m => by
    show K.add (f a) (sumK K f (l ++ m)) = K.add (K.add (f a) (sumK K f l)) (sumK K f m)
    rw [sumK_app' f l m, K.add_assoc]

theorem sumK_map'' {A B : Type} (f : B → R) (g : A → B) : ∀ l : List A, sumK K f (l.map g) = sumK K (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by
    show K.add (f (g a)) (sumK K f (l.map g)) = K.add (f (g a)) (sumK K (fun a => f (g a)) l)
    rw [sumK_map'' f g l]

/-- **Sum over a product space factorises.** -/
theorem sum_prod_factor : ∀ fs : List (Bool → R), sumK K (prodF K fs) (bools fs.length) = prodSum K fs
  | [] => by
    show K.add K.one K.zero = K.one
    exact DetChain.add_zero' K _
  | f :: fs => by
    show sumK K (prodF K (f :: fs)) ((bools fs.length).map (List.cons true) ++ (bools fs.length).map (List.cons false))
      = K.mul (K.add (f true) (f false)) (prodSum K fs)
    rw [sumK_app', sumK_map'', sumK_map'']
    show K.add (sumK K (fun c => K.mul (f true) (prodF K fs c)) (bools fs.length))
        (sumK K (fun c => K.mul (f false) (prodF K fs c)) (bools fs.length)) = _
    rw [← mul_sumK, ← mul_sumK, sum_prod_factor fs, ← DetChain.right_distrib]

def sgn (b : Bool) : R := match b with
  | true => K.one
  | false => K.neg K.one

def pwR (x : R) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (pwR x k) x

theorem pw_one' : ∀ n, pwR K K.one n = K.one
  | 0 => rfl
  | n + 1 => by show K.mul (pwR K K.one n) K.one = K.one; rw [pw_one' n, K.one_mul]

theorem negone_sq : K.mul (K.neg K.one) (K.neg K.one) = K.one := by
  rw [DetChain.neg_mul_left, K.one_mul, DetChain.neg_neg']

/-- `(−1)^(2m+1) = −1`. -/
theorem negone_odd : ∀ m, pwR K (K.neg K.one) (2 * m + 1) = K.neg K.one
  | 0 => by show K.mul K.one (K.neg K.one) = K.neg K.one; exact K.one_mul _
  | m + 1 => by
    show K.mul (K.mul (pwR K (K.neg K.one) (2 * m + 1)) (K.neg K.one)) (K.neg K.one) = K.neg K.one
    rw [negone_odd m, K.mul_assoc, negone_sq, K.mul_comm, K.one_mul]

/-- **An odd power of a ±1 variable integrates to zero.** -/
theorem sgnpow_odd (m : Nat) :
    K.add (pwR K (sgn K true) (2 * m + 1)) (pwR K (sgn K false) (2 * m + 1)) = K.zero := by
  show K.add (pwR K K.one (2 * m + 1)) (pwR K (K.neg K.one) (2 * m + 1)) = K.zero
  rw [pw_one', negone_odd, K.add_neg]

theorem prodSum_zero (fs : List (Bool → R)) (f : Bool → R) (hf : K.add (f true) (f false) = K.zero) :
    ∀ pre : List (Bool → R), prodSum K (pre ++ f :: fs) = K.zero
  | [] => by show K.mul (K.add (f true) (f false)) (prodSum K fs) = K.zero; rw [hf, DetChain.zero_mul']
  | g :: pre => by
    show K.mul (K.add (g true) (g false)) (prodSum K (pre ++ f :: fs)) = K.zero
    rw [prodSum_zero fs f hf pre, DetChain.mul_zero]

/-- **Open polymers vanish.** Links before and after the odd one carry arbitrary weights. -/
theorem open_vanishes (pre post : List (Bool → R)) (m : Nat) :
    sumK K (prodF K (pre ++ (fun b => pwR K (sgn K b) (2 * m + 1)) :: post))
      (bools (pre ++ (fun b => pwR K (sgn K b) (2 * m + 1)) :: post).length) = K.zero := by
  rw [sum_prod_factor]
  exact prodSum_zero K post _ (sgnpow_odd K m) pre

end LinkIntegral

#print axioms LinkIntegral.sumK_app'
#print axioms LinkIntegral.sumK_map''
#print axioms LinkIntegral.sum_prod_factor
#print axioms LinkIntegral.pw_one'
#print axioms LinkIntegral.negone_sq
#print axioms LinkIntegral.negone_odd
#print axioms LinkIntegral.sgnpow_odd
#print axioms LinkIntegral.prodSum_zero
#print axioms LinkIntegral.open_vanishes
