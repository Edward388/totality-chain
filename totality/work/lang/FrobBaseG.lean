/-
  lang/FrobBaseG — LGL Shimura step E9 (any genus: base change to F_(q^m)). Over F_(q^m) the Frobenius is F^m, so its
  roots are α_i^m and q becomes q^m. In terms of lang/FrobZetaG:
      (a^m)^n = a^(m n)                                                                          (pw_mul)
      N_n(q^m; α_1^m, …, α_k^m) = N_(m n)(q; α_1, …, α_k)                                         (base_change)
  so the zeta function of X over F_(q^m) is determined by that over F_q (its point counts are the N_(mn)), and every
  conclusion of lang/FrobZetaG (rationality) holds for the base change with the roots α_i^m.
    a1', one_pw, a1, a2, pw_add, pw_mul, psL_map, base_change
  Lean 4 core plus lang/FrobZetaG; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobZetaG

namespace FrobBaseG

open DetChain LibRing FrobPow4 FrobZetaG

section
variable {R : Type} (K : CRing R)

theorem a1' (x : R) : x = K.mul x K.one := by lib_ring

theorem one_pw : ∀ m : Nat, FrobPow4.pw K K.one m = K.one
  | 0 => rfl
  | m + 1 => by
    show K.mul (FrobPow4.pw K K.one m) K.one = K.one
    rw [one_pw m]
    exact (a1' K K.one).symm

theorem a1 (x : R) : x = K.mul x K.one := by lib_ring
theorem a2 (x y a : R) : K.mul (K.mul x y) a = K.mul x (K.mul y a) := by lib_ring

/-- a^(i + j) = a^i a^j. -/
theorem pw_add (a : R) (i : Nat) : ∀ j : Nat, FrobPow4.pw K a (i + j) = K.mul (FrobPow4.pw K a i) (FrobPow4.pw K a j)
  | 0 => a1 K (FrobPow4.pw K a i)
  | j + 1 => by
    show K.mul (FrobPow4.pw K a (i + j)) a = K.mul (FrobPow4.pw K a i) (K.mul (FrobPow4.pw K a j) a)
    rw [pw_add a i j]
    exact a2 K _ _ a

/-- **(a^m)^n = a^(m n).** -/
theorem pw_mul (a : R) (m : Nat) : ∀ n : Nat, FrobPow4.pw K (FrobPow4.pw K a m) n = FrobPow4.pw K a (m * n)
  | 0 => rfl
  | n + 1 => by
    show K.mul (FrobPow4.pw K (FrobPow4.pw K a m) n) (FrobPow4.pw K a m) = FrobPow4.pw K a (m * n + m)
    rw [pw_mul a m n, pw_add K a (m * n) m]

theorem psL_map (m n : Nat) : ∀ as : List R, psL K (as.map (fun a => FrobPow4.pw K a m)) n = psL K as (m * n)
  | [] => rfl
  | a :: t => by
    show K.add (FrobPow4.pw K (FrobPow4.pw K a m) n) (psL K (t.map (fun a => FrobPow4.pw K a m)) n) = K.add (FrobPow4.pw K a (m * n)) (psL K t (m * n))
    rw [pw_mul K a m n, psL_map m n t]

/-- **the counts over F_(q^m) are the N_(m n) over F_q.** -/
theorem base_change (q : R) (as : List R) (m n : Nat) :
    nL K (FrobPow4.pw K q m) (as.map (fun a => FrobPow4.pw K a m)) n = nL K q as (m * n) := by
  show K.add (K.add (FrobPow4.pw K K.one n) (FrobPow4.pw K (FrobPow4.pw K q m) n)) (K.neg (psL K (as.map (fun a => FrobPow4.pw K a m)) n))
    = K.add (K.add (FrobPow4.pw K K.one (m * n)) (FrobPow4.pw K q (m * n))) (K.neg (psL K as (m * n)))
  rw [pw_mul K q m n, psL_map K m n as, ← pw_mul K K.one m n, one_pw K m]

end

end FrobBaseG

#print axioms FrobBaseG.a1'
#print axioms FrobBaseG.one_pw
#print axioms FrobBaseG.a1
#print axioms FrobBaseG.a2
#print axioms FrobBaseG.pw_add
#print axioms FrobBaseG.pw_mul
#print axioms FrobBaseG.psL_map
#print axioms FrobBaseG.base_change
