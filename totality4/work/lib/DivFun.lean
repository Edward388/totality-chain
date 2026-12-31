/-
  lib/DivFun.lean — T46 shared library, cycle 825 (G791–G794): divisor function σ_k = id^k ⋆ 1.

    idk k n        (castN n)^k;  one1 n = 1
    sig k n        σ_k(n) = (idk ⋆ one1)(n) = Σ_{d∣n} d^k
    sig_mult       σ_k is multiplicative
    sig_pp         σ_k(p^e) = Σ_{j≤e} (p^j)^k   (cv form)
    tau_pp         τ(p^e) = e + 1   (k = 0)
    sig_lambert    [qⁿ] Σ_{m≤n} m^k q^m/(1 − q^m) = σ_k(n)   (1 ≤ n ≤ N)
  Lean 4 core only, no axioms.
-/
import lib.SigmaModP

namespace LibDivFun
open DetChain LibRing LibSum LibNewton LibDivs LibDivSum

variable {R : Type} (K : CRing R)

def idk (k n : Nat) : R := pw K (castN K n) k
def one1 (_ : Nat) : R := K.one
def sig (k n : Nat) : R := LibDirConv.dconv K (idk K k) (one1 K) n

theorem sig_eq (k n : Nat) : sig K k n = sum (toSemi K) (idk K k) (divs n) := by
  show sum (toSemi K) (fun d => K.mul (idk K k d) K.one) (divs n) = _
  apply sum_ext (toSemi K); intro d; generalize idk K k d = v; lib_ring

theorem idk_mult (k : Nat) : LibDirConv.Mult K (idk K k) := fun a b _ _ _ => by
  show pw K (castN K (a * b)) k = K.mul (pw K (castN K a) k) (pw K (castN K b) k)
  rw [LibRingZ.castN_mul']
  exact LibEuler.mul_pw_r K _ _ k

theorem one1_mult : LibDirConv.Mult K (one1 K) := fun _ _ _ _ _ => by
  show K.one = K.mul K.one K.one; lib_ring

/-- **σ_k is multiplicative.** -/
theorem sig_mult (k : Nat) : LibDirConv.Mult K (sig K k) := fun a b ha hb hc =>
  LibDirConv.dconv_mult K _ _ (idk_mult K k) (one1_mult K) a b ha hb hc

/-- **σ_k(p^e) = Σ_{j≤e} (p^j)^k.** -/
theorem sig_pp {p : Nat} (hp : LibPrimePow.Prime p) (k e : Nat) :
    sig K k (p ^ e) = cv K (fun j => idk K k (p ^ j)) (fun _ => K.one) e :=
  LibDirConvPow.dconv_pow K hp _ _ e

theorem cv_ones_one : ∀ e, cv K (fun _ => K.one) (fun _ => K.one) e = castN K (e + 1)
  | 0 => by show K.mul K.one K.one = K.add K.one K.zero; lib_ring
  | e + 1 => by
    show K.add (K.mul K.one K.one) (cv K (fun _ => K.one) (fun _ => K.one) e) = K.add K.one (castN K (e + 1))
    rw [cv_ones_one e]; generalize castN K (e + 1) = c; lib_ring

/-- **τ(p^e) = e + 1.** -/
theorem tau_pp {p : Nat} (hp : LibPrimePow.Prime p) (e : Nat) : sig K 0 (p ^ e) = castN K (e + 1) := by
  rw [sig_pp K hp 0 e]; exact cv_ones_one K e

/-- **[qⁿ] Σ m^k q^m/(1 − q^m) = σ_k(n).** -/
theorem sig_lambert (N k n : Nat) (h1 : 1 ≤ n) (hn : n ≤ N) :
    LibTPoly.coeff K N (sum (toSemi (LibTPoly.tpR K N)) (fun j => (LibTPoly.tpR K N).mul (LibTPChar.iota K N (idk K k (j + 1)))
      (LibTPLambert2.Lm K N (j + 1))) (rng n)) n = sig K k n := by
  rw [LibTPLambert2.lambert_divs K N (idk K k) n h1 hn, sig_eq]

end LibDivFun

#print axioms LibDivFun.sig_mult
#print axioms LibDivFun.tau_pp
#print axioms LibDivFun.sig_lambert

#print axioms LibDivFun.sig_eq
#print axioms LibDivFun.idk_mult
#print axioms LibDivFun.one1_mult
#print axioms LibDivFun.sig_pp
#print axioms LibDivFun.cv_ones_one
