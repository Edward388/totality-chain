/-
  lib/Mobius.lean — T46 shared library, cycle 293: the Möbius function.

  With values in a commutative ring K:
    muF f n        recursion with fuel f: μ(1) = 1, μ(n) = −Σ_{d ∣ n, d < n} μ(d)   (n ≠ 1)
    muF_stable     independent of fuel if f ≥ n
    mu n           muF (n + 1) n
    mu_rec         n ≥ 2 ⇒ μ(n) = −Σ_{d ∈ divsUpTo n (n − 1)} μ(d)
    mu_sum         n ≥ 2 ⇒ Σ_{d ∣ n} μ(d) = 0;  mu_sum_one: Σ_{d ∣ 1} μ(d) = 1
    divs_snoc      divs (m+1) = divsUpTo (m+1) m ++ [m+1]
  (Next: Möbius inversion.)
  Lean 4 core only, no axioms.
-/
import lib.DivSum

namespace LibMobius
open DetChain LibRing LibSum LibSemi LibDivs LibMod

variable {R : Type} (K : CRing R)

def muF : Nat → Nat → R
  | 0, _ => K.zero
  | f + 1, n => cond (Nat.beq n 1) K.one (K.neg (sum (toSemi K) (fun d => muF f d) (divsUpTo n (n - 1))))

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (beq_true e) h

theorem mem_lt {n d : Nat} (h : d ∈ divsUpTo n (n - 1)) : d ≤ n - 1 := (mem_divsUpTo h).2.1

/-- Adding one more unit of fuel gives the same value (n ≤ f + 1). -/
theorem muF_succ : ∀ f n, n ≤ f + 1 → muF K (f + 2) n = muF K (f + 1) n
  | 0, n, h => by
    cases n with
    | zero => rfl
    | succ m =>
      have : m = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ h) (Nat.zero_le _)
      rw [this]; rfl
  | f + 1, n, h => by
    show cond (Nat.beq n 1) K.one (K.neg (sum (toSemi K) (fun d => muF K (f + 2) d) (divsUpTo n (n - 1))))
      = cond (Nat.beq n 1) K.one (K.neg (sum (toSemi K) (fun d => muF K (f + 1) d) (divsUpTo n (n - 1))))
    rw [sum_ext_mem (toSemi K) _ _ _ (fun d hd => muF_succ f d (by
      have := mem_lt hd
      exact Nat.le_trans this (by
        cases n with
        | zero => exact Nat.zero_le _
        | succ m => show m + 1 - 1 ≤ f + 1; rw [LibNatSub.add_sub_r]; exact Nat.le_of_succ_le_succ h)))]

theorem muF_stable (n : Nat) : ∀ k, muF K (n + 1 + k) n = muF K (n + 1) n
  | 0 => rfl
  | k + 1 => by
    rw [show n + 1 + (k + 1) = (n + k) + 2 by lib_nat, muF_succ K (n + k) n (by
      show n ≤ n + k + 1; exact Nat.le_trans (Nat.le_add_right n k) (Nat.le_succ _)),
      show n + k + 1 = n + 1 + k by lib_nat]
    exact muF_stable n k

def mu (n : Nat) : R := muF K (n + 1) n

theorem muF_eq_mu {f n : Nat} (h : n + 1 ≤ f) : muF K f n = mu K n := by
  obtain ⟨k, hk⟩ := LibNatSub.le_ex h
  rw [hk]; exact muF_stable K n k

theorem mu_one : mu K 1 = K.one := rfl

theorem mu_rec (n : Nat) (hn : 2 ≤ n) : mu K n = K.neg (sum (toSemi K) (fun d => mu K d) (divsUpTo n (n - 1))) := by
  obtain ⟨m, hm⟩ := LibNatSub.le_ex hn
  rw [hm]
  show cond (Nat.beq (2 + m) 1) K.one (K.neg (sum (toSemi K) (fun d => muF K (2 + m) d) (divsUpTo (2 + m) (2 + m - 1)))) = _
  rw [beq_ne (show 2 + m ≠ 1 from fun e => by
    have : m + 1 + 1 = 0 + 1 := (show m + 1 + 1 = 2 + m by lib_nat).trans e
    exact Nat.noConfusion (Nat.succ.inj this))]
  show K.neg _ = _
  rw [sum_ext_mem (toSemi K) _ _ _ (fun d hd => muF_eq_mu K (by
    have := mem_lt hd
    rw [show 2 + m - 1 = m + 1 by rw [show 2 + m = (m + 1) + 1 by lib_nat]; exact LibNatSub.add_sub_r _ 1] at this
    show d + 1 ≤ 2 + m; rw [show 2 + m = (m + 1) + 1 by lib_nat]; exact Nat.succ_le_succ this))]

theorem divs_snoc (m : Nat) : divs (m + 1) = divsUpTo (m + 1) m ++ [m + 1] := by
  show divsUpTo (m + 1) m ++ cond (Nat.beq (LibVal.qr (m + 1) (m + 1)).2 0) [m + 1] [] = _
  rw [(LibVal.qr_spec (Nat.zero_lt_succ m) (m + 1)).2,
    md_zero_of_dvd (Nat.zero_lt_succ m) ⟨1, by lib_nat⟩]
  rfl

/-- **Σ_{d ∣ n} μ(d) = 0** (n ≥ 2). -/
theorem mu_sum (n : Nat) (hn : 2 ≤ n) : sum (toSemi K) (fun d => mu K d) (divs n) = K.zero := by
  obtain ⟨m, hm⟩ := LibNatSub.le_ex hn
  have hn' : n = (m + 1) + 1 := by rw [hm]; lib_nat
  rw [hn', divs_snoc, sum_append]
  show K.add (sum (toSemi K) (fun d => mu K d) (divsUpTo (m + 1 + 1) (m + 1))) (K.add (mu K (m + 1 + 1)) K.zero) = K.zero
  rw [mu_rec K (m + 1 + 1) (by rw [← hn']; exact hn), show m + 1 + 1 - 1 = m + 1 from LibNatSub.add_sub_r _ 1]
  lib_ring

theorem mu_sum_one : sum (toSemi K) (fun d => mu K d) (divs 1) = K.one := by
  show K.add (mu K 1) K.zero = K.one; rw [mu_one]; lib_ring

end LibMobius
#print axioms LibMobius.muF_succ
#print axioms LibMobius.mu_rec
#print axioms LibMobius.mu_sum
#print axioms LibMobius.mu_sum_one

#print axioms LibMobius.beq_ne
#print axioms LibMobius.mem_lt
#print axioms LibMobius.muF_stable
#print axioms LibMobius.muF_eq_mu
#print axioms LibMobius.mu_one
#print axioms LibMobius.divs_snoc
