/-
  lib/ExpBinom.lean — T46 shared library: the exponential terms multiply by the Cauchy product.
    wt a                    the weighted sequence i ↦ i·a_i (castN)
    conv_weight             any commutative ring:  conv (wt a) b T + conv a (wt b) T = T·conv a b T
                            (Σ_{i+j=T} (i + j) a_i b_j = T Σ_{i+j=T} a_i b_j)
    wt_et                   ordered field: k·x^k/k! = x·x^(k−1)/(k−1)!   (wt (et x) = sR (x·et x) pointwise)
    et_binom                (x + y)^n/n! = Σ_{i+j=n} x^i/i! · y^j/j!   (et (x+y) n = conv (et x) (et y) n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpCauchy
import lib.ConvAssoc

namespace LibExpBinom
open DetChain LibRing LibCS LibGron LibCauchy LibExpCauchy LibConvAnti LibConvProd LibConvAssoc

section gen
variable {R : Type} (K : CRing R)

def wt (a : Nat → R) : Nat → R := fun i => K.mul (castN K i) (a i)

/-- **Weight identity for the Cauchy product.** -/
theorem conv_weight : ∀ T (a b : Nat → R),
    K.add (conv K (wt K a) b T) (conv K a (wt K b) T) = K.mul (castN K T) (conv K a b T)
  | 0, a, b => by
    show K.add (K.mul (K.mul K.zero (a 0)) (b 0)) (K.mul (a 0) (K.mul K.zero (b 0))) = K.mul K.zero (K.mul (a 0) (b 0))
    generalize a 0 = u; generalize b 0 = v; lib_ring
  | T + 1, a, b => by
    have sh : conv K (fun i => wt K a (i + 1)) b T
        = K.add (conv K (wt K (fun i => a (i + 1))) b T) (conv K (fun i => a (i + 1)) b T) := by
      rw [← conv_add_l K]
      apply conv_ext_l K; intro i
      show K.mul (K.add K.one (castN K i)) (a (i + 1)) = K.add (K.mul (castN K i) (a (i + 1))) (a (i + 1))
      generalize castN K i = c; generalize a (i + 1) = u; lib_ring
    have ih := conv_weight T (fun i => a (i + 1)) b
    show K.add (K.add (K.mul (wt K a 0) (b (T + 1))) (conv K (fun i => wt K a (i + 1)) b T))
        (K.add (K.mul (a 0) (wt K b (T + 1))) (conv K (fun i => a (i + 1)) (wt K b) T))
      = K.mul (castN K (T + 1)) (K.add (K.mul (a 0) (b (T + 1))) (conv K (fun i => a (i + 1)) b T))
    rw [sh]
    show K.add (K.add (K.mul (K.mul K.zero (a 0)) (b (T + 1)))
        (K.add (conv K (wt K (fun i => a (i + 1))) b T) (conv K (fun i => a (i + 1)) b T)))
        (K.add (K.mul (a 0) (K.mul (K.add K.one (castN K T)) (b (T + 1)))) (conv K (fun i => a (i + 1)) (wt K b) T))
      = K.mul (K.add K.one (castN K T)) (K.add (K.mul (a 0) (b (T + 1))) (conv K (fun i => a (i + 1)) b T))
    generalize conv K (wt K (fun i => a (i + 1))) b T = p at ih ⊢
    generalize conv K (fun i => a (i + 1)) (wt K b) T = q at ih ⊢
    generalize conv K (fun i => a (i + 1)) b T = s at ih ⊢
    generalize castN K T = c at ih ⊢
    generalize a 0 = u; generalize b (T + 1) = v
    lib_lc K [ih] [K.one]

end gen

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem wt_et (x : R) (k : Nat) : wt K (et K P F x) (k + 1) = K.mul x (et K P F x k) := by
  have hc := cast_succ_pos K P F h10 k
  have hi := F.mul_inv (castN K (k + 1)) hc.2
  show K.mul (castN K (k + 1)) (K.mul (K.mul (et K P F x k) x) (F.inv (castN K (k + 1)))) = K.mul x (et K P F x k)
  generalize castN K (k + 1) = c at hi ⊢
  generalize F.inv c = d at hi ⊢
  generalize et K P F x k = t
  lib_lc K [hi] [K.mul t x]

include h10 in
theorem conv_wt_et (x : R) (b : Nat → R) (n : Nat) :
    conv K (wt K (et K P F x)) b (n + 1) = K.mul x (conv K (et K P F x) b n) := by
  have e : conv K (wt K (et K P F x)) b (n + 1) = conv K (sR K (fun k => K.mul x (et K P F x k))) b (n + 1) :=
    conv_ext_l K _ _ b (fun i => by
      cases i with
      | zero => show K.mul K.zero (et K P F x 0) = K.zero; lib_ring
      | succ k => exact wt_et K P F h10 x k) (n + 1)
  rw [e, conv_sR_l K, conv_smul_l K]

include h10 in
/-- **Exponential binomial theorem**: (x + y)^n/n! = Σ_{i+j=n} x^i/i! · y^j/j!. -/
theorem et_binom (x y : R) : ∀ n, et K P F (K.add x y) n = conv K (et K P F x) (et K P F y) n
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    have ih := et_binom x y n
    have w := conv_weight K (n + 1) (et K P F x) (et K P F y)
    rw [conv_wt_et K P F h10 x, conv_comm K (et K P F x) (wt K (et K P F y)), conv_wt_et K P F h10 y,
      conv_comm K (et K P F y) (et K P F x)] at w
    have hc := cast_succ_pos K P F h10 n
    have hi := F.mul_inv (castN K (n + 1)) hc.2
    show K.mul (K.mul (et K P F (K.add x y) n) (K.add x y)) (F.inv (castN K (n + 1))) = _
    rw [ih]
    generalize conv K (et K P F x) (et K P F y) (n + 1) = C1 at w ⊢
    generalize conv K (et K P F x) (et K P F y) n = C0 at w ⊢
    generalize castN K (n + 1) = c at hi w ⊢
    generalize F.inv c = d at hi ⊢
    lib_lc K [w, hi] [d, C1]

end LibExpBinom

#print axioms LibExpBinom.conv_weight
#print axioms LibExpBinom.wt_et
#print axioms LibExpBinom.conv_wt_et
#print axioms LibExpBinom.et_binom
