/-
  lang/OrdQ — T43, cycle 482: orders under x ↦ x^q (step O of the general-modulus Dirichlet plan).

  IsOrd x n  :⇔  x^n = 1 and x^f = 1 ⇒ n | f   (FTAChain divisibility).
    pw_pw        (x^a)^b = x^(a·b)
    coprime_dv   n ≥ 1, q prime, q ∤ n, n | q·f ⇒ n | f        (Val.dv_of_local + Val.ppow_cancel)
    ord_pow      IsOrd x n, q prime, q ∤ n ⇒ IsOrd (x^q) n
    ord_of_pow   IsOrd (x^q) n, n ≥ 1, q prime, finite field ⇒ IsOrd x n or IsOrd x (n·q)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Val
import lang.Order

namespace OrdQ

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

def IsOrd (x : R) (n : Nat) : Prop := Frobenius.pw K x n = K.one ∧ ∀ f, Frobenius.pw K x f = K.one → Dv n f

theorem pw_pw (x : R) (a : Nat) : ∀ b, Frobenius.pw K (Frobenius.pw K x a) b = Frobenius.pw K x (a * b)
  | 0 => rfl
  | b + 1 => by
    show K.mul (Frobenius.pw K (Frobenius.pw K x a) b) (Frobenius.pw K x a) = Frobenius.pw K x (a * b + a)
    rw [pw_pw x a b]
    exact (LinkIntegralZN.pw_add K x (a * b) a).symm

theorem pw_one1 : ∀ k, Frobenius.pw K K.one k = K.one
  | 0 => rfl
  | k + 1 => by show K.mul (Frobenius.pw K K.one k) K.one = K.one; rw [pw_one1 k]; exact K.one_mul K.one

theorem coprime_dv (n j f : Nat) (hn : 1 ≤ n) (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hqn : Dv (j + 1 + 1) n → False) (h : Dv n ((j + 1 + 1) * f)) : Dv n f := by
  refine Val.dv_of_local n n f (Nat.le_refl n) hn (fun r k hr hk => ?_)
  match k, hk with
  | 0, _ => exact ⟨f, by show f = f * 1; exact (Nat.mul_one f).symm⟩
  | k + 1, hk =>
    have hrq : Dv (r + 1 + 1) (j + 1 + 1) → False := fun hd => by
      rcases hq _ hd with e | e
      · exact Nat.noConfusion (Nat.succ.inj e)
      · apply hqn
        rw [← e]
        exact dv_trans _ _ _ ⟨(r + 1 + 1) ^ k, rfl⟩ hk
    exact Val.ppow_cancel r (j + 1 + 1) hr hrq (k + 1) f (dv_trans _ _ _ hk h)

theorem ord_pow (x : R) (n j : Nat) (hx : IsOrd K x n) (hn : 1 ≤ n)
    (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hqn : Dv (j + 1 + 1) n → False) :
    IsOrd K (Frobenius.pw K x (j + 1 + 1)) n := by
  refine ⟨?_, fun f hf => ?_⟩
  · rw [pw_pw, Nat.mul_comm, ← pw_pw, hx.1, pw_one1]
  · rw [pw_pw] at hf
    exact coprime_dv n j f hn hq hqn (hx.2 _ hf)

theorem ord_of_pow [DecidableEq R] (x : R) (n j : Nat) (hx : IsOrd K (Frobenius.pw K x (j + 1 + 1)) n) (hn : 1 ≤ n)
    (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) :
    IsOrd K x n ∨ IsOrd K x (n * (j + 1 + 1)) := by
  obtain ⟨n', hn'⟩ := Cheb.le_dest2 1 n hn
  have hN : Frobenius.pw K x (n' * (j + 1 + 1) + (j + 1) + 1) = K.one := by
    rw [show n' * (j + 1 + 1) + (j + 1) + 1 = (j + 1 + 1) * n by rw [← hn']; lib_nat, ← pw_pw]; exact hx.1
  obtain ⟨d, hd, hmin⟩ := Order.ord_exists K x _ hN
  have hO : IsOrd K x (d + 1) := ⟨hd, fun f hf => Order.ord_dvd K x d hd hmin f hf⟩
  -- n | d + 1
  have h1 : Dv n (d + 1) := hx.2 _ (by rw [pw_pw, Nat.mul_comm, ← pw_pw, hd, pw_one1])
  -- d + 1 | n q
  have h2 : Dv (d + 1) (n * (j + 1 + 1)) := hO.2 _ (by rw [Nat.mul_comm, ← pw_pw, hx.1])
  obtain ⟨t, ht⟩ := h1
  obtain ⟨u, hu⟩ := h2
  have htq : Dv t (j + 1 + 1) := ⟨u, by
    apply mul_cancel n'
    rw [hn']
    calc n * (j + 1 + 1) = u * (d + 1) := hu
      _ = n * (u * t) := by rw [ht]; generalize n = N; lib_nat⟩
  rcases hq t htq with e | e
  · left; rw [ht, e, Nat.one_mul] at hO; exact hO
  · right; rw [ht, e, Nat.mul_comm] at hO; exact hO

end OrdQ

#print axioms OrdQ.pw_pw
#print axioms OrdQ.pw_one1
#print axioms OrdQ.coprime_dv
#print axioms OrdQ.ord_pow
#print axioms OrdQ.ord_of_pow
