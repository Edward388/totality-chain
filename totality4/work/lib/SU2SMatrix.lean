/-
  lib/SU2SMatrix.lean — T46 shared library: orthogonality of the level-k SU(2) S-matrix in root-of-unity form.
  q, q' with q q' = 1 in a commutative ring; sv a j = (q^j)^(a+1) − (q'^j)^(a+1)  (2i sin((a+1) j theta) up to scale).
    sS, sS_add, sS_neg, sS_congr      finite sums Σ_(j<N) f j (pointwise congruence without funext)
    pw_add, mul_pw, pw_swap, pw_one'  power rules
    sv_weyl        sv a j = (q^j − q'^j) chi_a(q^j + q'^j, 1)                 (Weyl: S-matrix = characters at roots)
    s_term         sv (b+r) j · sv b j = x^(2b+r+2) + y^(2b+r+2) − x^r − y^r   (x = q^j, y = q'^j)
    s_sum          Σ_(j<N) sv (b+r) j sv b j = gS(q^M) + gS(q'^M) − gS(q^r) − gS(q'^r),  M = 2b+r+2
    inv_pow, inv_ne    q^N = 1 -> q'^N = 1;  q^m ≠ 1 -> q'^m ≠ 1
    s_orth         domain, q^N = 1, q^(r+1) ≠ 1, q^(2b+r+3) ≠ 1  ->  Σ_(j<N) sv (b+r+1) j sv b j = 0
    s_diag         domain, q^N = 1, q^(2b+2) ≠ 1  ->  Σ_(j<N) sv b j sv b j = −2N
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CharOrth
import lib.SU2Weyl

namespace LibSU2SMatrix
open DetChain LibRing LibCharOrth

variable {R : Type} (K : CRing R)

def sS (f : Nat → R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (f N) (sS f N)

theorem sS_add (f g : Nat → R) : ∀ N, sS K (fun j => K.add (f j) (g j)) N = K.add (sS K f N) (sS K g N)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | N + 1 => by
    show K.add (K.add (f N) (g N)) (sS K (fun j => K.add (f j) (g j)) N) = K.add (K.add (f N) (sS K f N)) (K.add (g N) (sS K g N))
    rw [sS_add f g N]; generalize f N = a; generalize g N = b; generalize sS K f N = c; generalize sS K g N = d; lib_ring

theorem sS_neg (f : Nat → R) : ∀ N, sS K (fun j => K.neg (f j)) N = K.neg (sS K f N)
  | 0 => by show K.zero = K.neg K.zero; lib_ring
  | N + 1 => by
    show K.add (K.neg (f N)) (sS K (fun j => K.neg (f j)) N) = K.neg (K.add (f N) (sS K f N))
    rw [sS_neg f N]; generalize f N = a; generalize sS K f N = c; lib_ring

theorem sS_congr (f g : Nat → R) (h : ∀ j, f j = g j) : ∀ N, sS K f N = sS K g N
  | 0 => rfl
  | N + 1 => by
    show K.add (f N) (sS K f N) = K.add (g N) (sS K g N)
    rw [h N, sS_congr f g h N]

theorem sS_gS (z : R) : ∀ N, sS K (fun j => pw K z j) N = gS K z N
  | 0 => rfl
  | N + 1 => by
    show K.add (pw K z N) (sS K (fun j => pw K z j) N) = K.add (pw K z N) (gS K z N)
    rw [sS_gS z N]

theorem pw_add (x : R) (m : Nat) : ∀ n, pw K x (m + n) = K.mul (pw K x m) (pw K x n)
  | 0 => by show pw K x m = K.mul (pw K x m) K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K x (m + n)) x = K.mul (pw K x m) (K.mul (pw K x n) x)
    rw [pw_add x m n]; generalize pw K x m = a; generalize pw K x n = b; lib_ring

theorem mul_pw (x y : R) : ∀ n, pw K (K.mul x y) n = K.mul (pw K x n) (pw K y n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul x y) n) (K.mul x y) = K.mul (K.mul (pw K x n) x) (K.mul (pw K y n) y)
    rw [mul_pw x y n]; generalize pw K x n = a; generalize pw K y n = b; lib_ring

theorem pw_one' : ∀ n, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul (pw K K.one n) K.one = K.one
    rw [pw_one' n]; lib_ring

theorem pw_swap (x : R) (m : Nat) : ∀ n, pw K (pw K x m) n = pw K (pw K x n) m
  | 0 => by show K.one = pw K K.one m; rw [pw_one']
  | n + 1 => by
    show K.mul (pw K (pw K x m) n) (pw K x m) = pw K (K.mul (pw K x n) x) m
    rw [pw_swap x m n, mul_pw]

/-- one S-matrix entry (unnormalised): sv a j = (q^j)^(a+1) − (q'^j)^(a+1). -/
def sv (q q' : R) (a j : Nat) : R := K.add (pw K (pw K q j) (a + 1)) (K.neg (pw K (pw K q' j) (a + 1)))

/-- **Weyl: sv a j = (q^j − q'^j) chi_a(q^j + q'^j, 1).** -/
theorem sv_weyl (q q' : R) (hq : K.mul q q' = K.one) (a j : Nat) :
    sv K q q' a j = K.mul (K.add (pw K q j) (K.neg (pw K q' j)))
      (LibSU2Char.chi K (K.add (pw K q j) (pw K q' j)) K.one a) := by
  have w := (LibSU2Weyl.weyl K (pw K q j) (pw K q' j) a).1
  rw [← mul_pw, hq, pw_one'] at w
  rw [w]; rfl

/-- **The product of two entries, x = q^j, y = q'^j.** -/
theorem s_term (q q' : R) (hq : K.mul q q' = K.one) (b r j : Nat) :
    K.mul (sv K q q' (b + r) j) (sv K q q' b j)
      = K.add (K.add (pw K (pw K q (2 * b + r + 2)) j) (pw K (pw K q' (2 * b + r + 2)) j))
          (K.neg (K.add (pw K (pw K q r) j) (pw K (pw K q' r) j))) := by
  have hxy : K.mul (pw K (pw K q j) (b + 1)) (pw K (pw K q' j) (b + 1)) = K.one := by
    rw [← mul_pw, ← mul_pw, hq, pw_one', pw_one']
  rw [pw_swap K q (2 * b + r + 2), pw_swap K q' (2 * b + r + 2), pw_swap K q r, pw_swap K q' r]
  show K.mul (K.add (pw K (pw K q j) (b + r + 1)) (K.neg (pw K (pw K q' j) (b + r + 1))))
      (K.add (pw K (pw K q j) (b + 1)) (K.neg (pw K (pw K q' j) (b + 1)))) = _
  rw [show b + r + 1 = r + (b + 1) by lib_nat, show 2 * b + r + 2 = r + (b + 1) + (b + 1) by lib_nat,
    pw_add K (pw K q j) (r + (b + 1)) (b + 1), pw_add K (pw K q' j) (r + (b + 1)) (b + 1),
    pw_add K (pw K q j) r (b + 1), pw_add K (pw K q' j) r (b + 1)]
  generalize pw K (pw K q j) (b + 1) = X at hxy ⊢; generalize pw K (pw K q' j) (b + 1) = Y at hxy ⊢
  generalize pw K (pw K q j) r = Xr; generalize pw K (pw K q' j) r = Yr
  have key : K.mul (K.add (K.mul Xr X) (K.neg (K.mul Yr Y))) (K.add X (K.neg Y))
      = K.add (K.add (K.mul (K.mul Xr X) X) (K.mul (K.mul Yr Y) Y)) (K.neg (K.add (K.mul Xr (K.mul X Y)) (K.mul Yr (K.mul X Y)))) := by
    lib_ring
  rw [key, hxy]; lib_ring

/-- **The orthogonality sum in geometric sums.** -/
theorem s_sum (q q' : R) (hq : K.mul q q' = K.one) (b r N : Nat) :
    sS K (fun j => K.mul (sv K q q' (b + r) j) (sv K q q' b j)) N
      = K.add (K.add (gS K (pw K q (2 * b + r + 2)) N) (gS K (pw K q' (2 * b + r + 2)) N))
          (K.neg (K.add (gS K (pw K q r) N) (gS K (pw K q' r) N))) := by
  rw [sS_congr K _ _ (s_term K q q' hq b r) N, sS_add, sS_add, sS_neg, sS_add, sS_gS, sS_gS, sS_gS, sS_gS]

theorem inv_pow (q q' : R) (hq : K.mul q q' = K.one) (N : Nat) (hN : pw K q N = K.one) : pw K q' N = K.one := by
  have e := mul_pw K q q' N
  rw [hq, pw_one', hN] at e
  rw [e]; generalize pw K q' N = y; lib_ring

theorem inv_ne (q q' : R) (hq : K.mul q q' = K.one) (m : Nat) (h : pw K q m ≠ K.one) : pw K q' m ≠ K.one := fun e => by
  apply h
  have f := mul_pw K q q' m
  rw [hq, pw_one', e] at f
  rw [f]; generalize pw K q m = x; lib_ring

theorem gS_root (hK : NoZD K) (z : R) (N : Nat) (hN : pw K z N = K.one) (m : Nat) (hm : pw K z m ≠ K.one) :
    gS K (pw K z m) N = K.zero := by
  apply gS_zero K hK
  · rw [pw_swap, hN, pw_one']
  · exact hm

/-- **Off-diagonal orthogonality: Σ_(j<N) sv (b+r+1) j sv b j = 0.** -/
theorem s_orth (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N : Nat) (hN : pw K q N = K.one)
    (b r : Nat) (h1 : pw K q (r + 1) ≠ K.one) (h2 : pw K q (2 * b + (r + 1) + 2) ≠ K.one) :
    sS K (fun j => K.mul (sv K q q' (b + (r + 1)) j) (sv K q q' b j)) N = K.zero := by
  have hN' := inv_pow K q q' hq N hN
  rw [s_sum K q q' hq, gS_root K hK q N hN _ h2, gS_root K hK q' N hN' _ (inv_ne K q q' hq _ h2),
    gS_root K hK q N hN _ h1, gS_root K hK q' N hN' _ (inv_ne K q q' hq _ h1)]
  lib_ring

theorem gS_one : ∀ N, gS K K.one N = castN K N
  | 0 => rfl
  | N + 1 => by
    show K.add (pw K K.one N) (gS K K.one N) = K.add K.one (castN K N)
    rw [pw_one', gS_one N]

/-- **Diagonal: Σ_(j<N) sv b j sv b j = −2N.** -/
theorem s_diag (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N : Nat) (hN : pw K q N = K.one)
    (b : Nat) (h2 : pw K q (2 * b + 0 + 2) ≠ K.one) :
    sS K (fun j => K.mul (sv K q q' b j) (sv K q q' b j)) N = K.neg (K.add (castN K N) (castN K N)) := by
  have hN' := inv_pow K q q' hq N hN
  have s := s_sum K q q' hq b 0 N
  rw [show b + 0 = b from rfl] at s
  rw [s, gS_root K hK q N hN _ h2, gS_root K hK q' N hN' _ (inv_ne K q q' hq _ h2)]
  show K.add (K.add K.zero K.zero) (K.neg (K.add (gS K K.one N) (gS K K.one N))) = _
  rw [gS_one]; generalize castN K N = c; lib_ring

end LibSU2SMatrix

#print axioms LibSU2SMatrix.sS_congr
#print axioms LibSU2SMatrix.pw_swap
#print axioms LibSU2SMatrix.sv_weyl
#print axioms LibSU2SMatrix.s_term
#print axioms LibSU2SMatrix.s_sum
#print axioms LibSU2SMatrix.inv_pow
#print axioms LibSU2SMatrix.inv_ne
#print axioms LibSU2SMatrix.s_orth
#print axioms LibSU2SMatrix.s_diag

#print axioms LibSU2SMatrix.sS_add
#print axioms LibSU2SMatrix.sS_neg
#print axioms LibSU2SMatrix.sS_gS
#print axioms LibSU2SMatrix.pw_add
#print axioms LibSU2SMatrix.mul_pw
#print axioms LibSU2SMatrix.pw_one'
#print axioms LibSU2SMatrix.gS_root
#print axioms LibSU2SMatrix.gS_one
