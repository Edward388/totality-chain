/-
  ym/DiagT — T45, G35b-2 (step D2g): for a diagonal matrix D = (a, 0; 0, c), T_n(D) = Σ_k a^k c^{n−k} = S_n(a + c, −ac).
  Lean 4 core only, no axioms.
-/
import ym.ConjComp

namespace DiagT

open DetChain LibRing LibSum Homog HomogId MatId MatTrace ChebSum ConjComp

variable {R : Type} (K : CRing R)

def Dm (a c : R) : M2 R := ⟨a, K.zero, K.zero, c⟩

def H (a c : R) (n : Nat) : R := sum (toSemi K) (fun k => K.mul (pw K a k) (pw K c (n - k))) (rng (n + 1))

theorem mulLin_0q (f : Nat → R) (q : R) : ∀ m, mulLin K f K.zero q m = K.mul q (f m)
  | 0 => rfl
  | m + 1 => by show K.add (K.mul K.zero (f m)) (K.mul q (f (m + 1))) = _; lib_ring

theorem iter_0q (f : Nat → R) (q : R) : ∀ D m, iterLin K f K.zero q D m = K.mul (pw K q D) (f m)
  | 0, m => by show f m = K.mul K.one (f m); rw [K.one_mul]
  | D + 1, m => by
    show mulLin K (iterLin K f K.zero q D) K.zero q m = K.mul (K.mul (pw K q D) q) (f m)
    rw [mulLin_0q, iter_0q f q D m]; lib_ring

theorem T_diag (a c : R) (n : Nat) : MatTrace.T K (Dm K a c) n = H K a c n := by
  unfold MatTrace.T H
  apply sum_ext; intro k
  show iterLin K (linC K k a K.zero) K.zero c (n - k) k = _
  rw [iter_0q]
  show K.mul (pw K c (n - k)) (K.mul (castN K (LibBinom.C k k)) (K.mul (pw K a k) (pw K K.zero (k - k)))) = _
  rw [C_self, sub_self']
  show K.mul _ (K.mul (K.add K.one K.zero) (K.mul _ K.one)) = _; lib_ring

theorem H_succ_c (a c : R) (n : Nat) : H K a c (n + 1) = K.add (K.mul c (H K a c n)) (pw K a (n + 1)) := by
  unfold H
  rw [sum_rng_succ (toSemi K) _ (n + 1), HomogT.mul_sumK]
  rw [show n + 1 - (n + 1) = 0 from sub_self' (n + 1)]
  show K.add _ (K.mul _ K.one) = K.add _ _
  have e : sum (toSemi K) (fun k => K.mul (pw K a k) (pw K c (n + 1 - k))) (rng (n + 1))
      = sum (toSemi K) (fun k => K.mul c (K.mul (pw K a k) (pw K c (n - k)))) (rng (n + 1)) := by
    apply sum_ext_mem; intro k hk
    show K.mul _ (pw K c (n + 1 - k)) = _
    rw [sub_le_succ (LibBinom.mem_rng hk)]
    show K.mul _ (K.mul (pw K c (n - k)) c) = _; lib_ring
  rw [e]; lib_ring

theorem H_succ_a (a c : R) (n : Nat) : H K a c (n + 1) = K.add (K.mul a (H K a c n)) (pw K c (n + 1)) := by
  unfold H
  rw [Homog.sum_shift K _ (n + 1), HomogT.mul_sumK]
  show K.add (K.mul K.one (pw K c (n + 1))) _ = _
  have e : sum (toSemi K) (fun k => K.mul (pw K a (k + 1)) (pw K c (n + 1 - (k + 1)))) (rng (n + 1))
      = sum (toSemi K) (fun k => K.mul a (K.mul (pw K a k) (pw K c (n - k)))) (rng (n + 1)) := by
    apply sum_ext; intro k
    rw [ss]; show K.mul (K.mul (pw K a k) a) _ = _; lib_ring
  rw [e]; lib_ring

/-- **diagonal trace = Chebyshev sum** -/
theorem H_eq_S (a c : R) : ∀ n, H K a c n = S K (K.add a c) (K.neg (K.mul a c)) n
  | 0 => by rw [S_zero]; show K.add (K.mul K.one K.one) K.zero = K.one; lib_ring
  | 1 => by
    rw [S_one]
    show K.add (K.mul K.one (pw K c 1)) (K.add (K.mul (pw K a 1) (pw K c 0)) K.zero) = K.add a c
    show K.add (K.mul K.one (K.mul K.one c)) (K.add (K.mul (K.mul K.one a) K.one) K.zero) = K.add a c; lib_ring
  | n + 2 => by
    rw [S_rec, ← H_eq_S a c (n + 1), ← H_eq_S a c n]
    rw [H_succ_c K a c (n + 1), H_succ_a K a c n]
    show K.add (K.mul c (K.add (K.mul a (H K a c n)) (K.mul (pw K c n) c))) (K.mul (K.mul (pw K a n) a) a)
      = K.add (K.mul (K.add a c) (K.add (K.mul a (H K a c n)) (K.mul (pw K c n) c))) (K.mul (K.neg (K.mul a c)) (H K a c n))
    have hc := H_succ_c K a c n
    rw [H_succ_a K a c n] at hc
    have p1 : pw K c (n + 1) = K.mul (pw K c n) c := rfl
    have p2 : pw K a (n + 1) = K.mul (pw K a n) a := rfl
    rw [p1, p2] at hc
    -- a H + c^{n+1} = c H + a^{n+1}
    generalize H K a c n = h at hc ⊢
    generalize pw K a n = A at hc ⊢
    generalize pw K c n = C at hc ⊢
    have hc' : K.mul (K.mul A a) a = K.add (K.mul a (K.add (K.mul a h) (K.mul C c))) (K.neg (K.mul a (K.mul c h))) := by
      have : K.mul A a = K.add (K.add (K.mul a h) (K.mul C c)) (K.neg (K.mul c h)) := by
        have t1 : K.mul A a = K.add (K.add (K.mul c h) (K.mul A a)) (K.neg (K.mul c h)) := by lib_ring
        rw [t1, ← hc]
      rw [this]; lib_ring
    rw [hc']; lib_ring

/-- **T_n(D) = S_n(a + c, −ac)** -/
theorem T_diag_cheb (a c : R) (n : Nat) : MatTrace.T K (Dm K a c) n = S K (K.add a c) (K.neg (K.mul a c)) n := by
  rw [T_diag, H_eq_S]

end DiagT

#print axioms DiagT.T_diag
#print axioms DiagT.H_eq_S
#print axioms DiagT.T_diag_cheb
