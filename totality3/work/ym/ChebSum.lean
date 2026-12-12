/-
  ym/ChebSum — T45, G35b-2 (step D2d, part 2): the sums S_n = Σ_{k ≤ n} (−d)^k C(n−k, k) t^{n−2k} obey the Chebyshev
  recursion S_{n+2} = t S_{n+1} − d S_n, S_0 = 1, S_1 = t. Lean 4 core only, no axioms.
-/
import ym.Companion
import ym.HomogT

namespace ChebSum

open DetChain LibRing LibSum Homog HomogId MatId

variable {R : Type} (K : CRing R)

def f (t e : R) (n k : Nat) : R :=
  K.mul (pw K e k) (K.mul (castN K (LibBinom.C (n - k) k)) (pw K t ((n - k) - k)))

def S (t e : R) (n : Nat) : R := sum (toSemi K) (f K t e n) (rng (n + 1))

theorem ge_split {a b : Nat} (h : b ≤ a) : ∃ j, a + 1 = b + 1 + j := by
  cases Nat.lt_or_ge b a with
  | inl hl => obtain ⟨j, e⟩ := lt_split hl; exact ⟨j + 1, by rw [e]; lib_nat⟩
  | inr hg => exact ⟨0, by rw [Nat.le_antisymm h hg]⟩

/-- per-term recursion (e = −d) -/
theorem f_step (t e : R) (n k : Nat) (hk : k < n + 1) :
    f K t e (n + 2) (k + 1) = K.add (K.mul e (f K t e n k)) (K.mul t (f K t e (n + 1) (k + 1))) := by
  unfold f
  have h1 : (n + 2) - (k + 1) = (n - k) + 1 := by rw [show n + 2 = (n + 1) + 1 from rfl, ss]; exact sub_le_succ hk
  have h2 : (n + 1) - (k + 1) = n - k := ss n k
  rw [h1, h2, LibBinom.pascal, LibBinom.castN_add, ss]
  cases Nat.lt_or_ge k (n - k) with
  | inl hl =>
    rw [LibBinom.sub_succ_eq hl]
    have p1 : pw K t (n - k - (k + 1) + 1) = K.mul (pw K t (n - k - (k + 1))) t := rfl
    have p2 : pw K e (k + 1) = K.mul (pw K e k) e := rfl
    rw [p1, p2]
    generalize pw K t (n - k - (k + 1)) = P
    generalize pw K e k = E
    lib_ring
  | inr hg =>
    obtain ⟨j, e'⟩ := ge_split hg
    have hz : LibBinom.C (n - k) (k + 1) = 0 := by rw [e']; exact LibBinom.C_gt _ _
    rw [hz]
    have c0 : castN K 0 = K.zero := rfl
    rw [c0]
    have p2 : pw K e (k + 1) = K.mul (pw K e k) e := rfl
    rw [p2]
    lib_ring

theorem f_zero (t e : R) (n : Nat) : f K t e n 0 = pw K t n := by
  show K.mul K.one (K.mul (castN K (LibBinom.C n 0)) (pw K t n)) = pw K t n
  rw [LibBinom.C_zero_right]; show K.mul K.one (K.mul (K.add K.one K.zero) _) = _; lib_ring

theorem f_top (t e : R) (n : Nat) : f K t e (n + 2) (n + 2) = K.zero := by
  show K.mul _ (K.mul (castN K (LibBinom.C ((n + 2) - (n + 2)) (n + 2))) _) = K.zero
  rw [sub_self', show LibBinom.C 0 (n + 2) = 0 from LibBinom.C_gt 0 (n + 1)]
  show K.mul _ (K.mul K.zero _) = K.zero; lib_ring

/-- **Chebyshev recursion** S_{n+2} = t S_{n+1} + e S_n (e = −d) -/
theorem S_rec (t e : R) (n : Nat) : S K t e (n + 2) = K.add (K.mul t (S K t e (n + 1))) (K.mul e (S K t e n)) := by
  unfold S
  rw [Homog.sum_shift K _ (n + 2), sum_rng_succ (toSemi K) _ (n + 1), f_top]
  rw [Homog.sum_shift K _ (n + 1)]
  have hs : sum (toSemi K) (fun k => f K t e (n + 2) (k + 1)) (rng (n + 1))
      = K.add (K.mul e (sum (toSemi K) (f K t e n) (rng (n + 1))))
          (K.mul t (sum (toSemi K) (fun k => f K t e (n + 1) (k + 1)) (rng (n + 1)))) := by
    rw [HomogT.mul_sumK, HomogT.mul_sumK, ← Homog.sum_addK]
    apply sum_ext_mem; intro k hk
    exact f_step K t e n k (LibBinom.mem_rng hk)
  show K.add (f K t e (n + 2) 0) (K.add (sum (toSemi K) (fun k => f K t e (n + 2) (k + 1)) (rng (n + 1))) K.zero) = _
  rw [hs, f_zero, f_zero]
  generalize sum (toSemi K) (f K t e n) (rng (n + 1)) = A
  generalize sum (toSemi K) (fun k => f K t e (n + 1) (k + 1)) (rng (n + 1)) = B
  show K.add (K.mul (K.mul (pw K t n) t) t) _ = K.add (K.mul t (K.add (K.mul (pw K t n) t) B)) _
  lib_ring

theorem S_zero (t e : R) : S K t e 0 = K.one := by
  show K.add (f K t e 0 0) K.zero = K.one; rw [f_zero]; show K.add K.one K.zero = K.one; lib_ring

theorem S_one (t e : R) : S K t e 1 = t := by
  show K.add (f K t e 1 0) (K.add (f K t e 1 1) K.zero) = t
  rw [f_zero]
  show K.add (K.mul K.one t) (K.add (K.mul (K.mul K.one e) (K.mul (castN K (LibBinom.C 0 1)) _)) K.zero) = t
  rw [show LibBinom.C 0 1 = 0 from rfl]; show K.add _ (K.add (K.mul _ (K.mul K.zero _)) K.zero) = t; lib_ring

/-- companion matrix: ℓ₁ = −d·Y, ℓ₂ = X + t·Y (trace t, determinant d) -/
def Cm (t d : R) : M2 R := ⟨K.zero, K.neg d, K.one, t⟩

theorem linC_0 (k : Nat) (x t : R) : ∀ i, linC K k K.zero x i = K.mul (pw K x k) (linC K 0 K.one t i)
  | 0 => by
    show K.mul (castN K (LibBinom.C k 0)) (K.mul K.one (pw K x (k - 0)))
      = K.mul (pw K x k) (K.mul (castN K (LibBinom.C 0 0)) (K.mul K.one (pw K t 0)))
    rw [LibBinom.C_zero_right, LibBinom.C_zero_right]
    show K.mul (K.add K.one K.zero) (K.mul K.one (pw K x k)) = K.mul (pw K x k) (K.mul (K.add K.one K.zero) (K.mul K.one K.one))
    lib_ring
  | j + 1 => by
    show K.mul _ (K.mul (pw K K.zero (j + 1)) _) = K.mul (pw K x k) (K.mul (castN K (LibBinom.C 0 (j + 1))) _)
    rw [pw_zero_succ, show LibBinom.C 0 (j + 1) = 0 from (show j + 1 = 0 + 1 + j by lib_nat) ▸ LibBinom.C_gt 0 j]
    show _ = K.mul _ (K.mul K.zero _); lib_ring

/-- **the companion trace is the Chebyshev sum** -/
theorem T_Cm (t d : R) (n : Nat) : MatTrace.T K (Cm K t d) n = S K t (K.neg d) n := by
  unfold MatTrace.T S
  apply sum_ext; intro k
  show iterLin K (linC K k K.zero (K.neg d)) K.one t (n - k) k = f K t (K.neg d) n k
  rw [Companion.iter_linC K (pw K (K.neg d) k) _ K.one t (linC_0 K k (K.neg d) t)]
  show K.mul (pw K (K.neg d) k) (K.mul (castN K (LibBinom.C (n - k) k)) (K.mul (pw K K.one k) (pw K t ((n - k) - k))))
    = K.mul (pw K (K.neg d) k) (K.mul (castN K (LibBinom.C (n - k) k)) (pw K t ((n - k) - k)))
  rw [pw_one]; lib_ring

end ChebSum

#print axioms ChebSum.f_step
#print axioms ChebSum.S_rec
#print axioms ChebSum.S_zero
#print axioms ChebSum.S_one
#print axioms ChebSum.T_Cm
