/-
  ym/MatId — T45, G35b-2 (step D2b): the representation matrix of the identity is the identity:
  Mat ⟨1, 0, 0, 1⟩ n m k = [m = k]. Lean 4 core only, no axioms.
-/
import ym.HomogId

namespace MatId

open DetChain LibRing LibSum Homog HomogId

variable {R : Type} (K : CRing R)

theorem C_self : ∀ k, LibBinom.C k k = 1
  | 0 => rfl
  | k + 1 => by
    rw [LibBinom.pascal, C_self k]
    have := LibBinom.C_gt k 0
    rw [show k + 1 + 0 = k + 1 from rfl] at this
    rw [this]

def I2 : M2 R := ⟨K.one, K.zero, K.zero, K.one⟩

theorem pw_zero_succ : ∀ j, pw K K.zero (j + 1) = K.zero
  | j => by show K.mul (pw K K.zero j) K.zero = K.zero; lib_ring

theorem mulLin_01 (c : Nat → R) : ∀ m, mulLin K c K.zero K.one m = c m
  | 0 => by show K.mul K.one (c 0) = c 0; rw [K.one_mul]
  | m + 1 => by show K.add (K.mul K.zero (c m)) (K.mul K.one (c (m + 1))) = c (m + 1); lib_ring

theorem iterLin_01 (c : Nat → R) : ∀ d m, iterLin K c K.zero K.one d m = c m
  | 0, _ => rfl
  | d + 1, m => by
    show mulLin K (iterLin K c K.zero K.one d) K.zero K.one m = c m
    rw [mulLin_01, iterLin_01 c d m]

theorem sub_self' : ∀ k : Nat, k - k = 0
  | 0 => rfl
  | k + 1 => by rw [ss, sub_self' k]

theorem lt_split : ∀ {k m : Nat}, k < m → ∃ j, m = k + 1 + j
  | 0, m + 1, _ => ⟨m, by lib_nat⟩
  | k + 1, m + 1, h => by
    obtain ⟨j, e⟩ := lt_split (Nat.lt_of_succ_lt_succ h)
    exact ⟨j, by rw [e]; lib_nat⟩
  | _, 0, h => absurd h (Nat.not_lt_zero _)

theorem mat_I_diag (n k : Nat) : Mat K (I2 K) n k k = K.one := by
  show iterLin K (linC K k K.one K.zero) K.zero K.one (n - k) k = K.one
  rw [iterLin_01]
  show K.mul (castN K (LibBinom.C k k)) (K.mul (pw K K.one k) (pw K K.zero (k - k))) = K.one
  rw [C_self, pw_one, sub_self']
  show K.mul (K.add K.one K.zero) (K.mul K.one K.one) = K.one; lib_ring

theorem mat_I_off (n m k : Nat) (h : m ≠ k) : Mat K (I2 K) n m k = K.zero := by
  show iterLin K (linC K k K.one K.zero) K.zero K.one (n - k) m = K.zero
  rw [iterLin_01]
  show K.mul (castN K (LibBinom.C k m)) (K.mul (pw K K.one m) (pw K K.zero (k - m))) = K.zero
  cases Nat.lt_or_ge m k with
  | inl hl =>
    rw [LibBinom.sub_succ_eq hl, pw_zero_succ]; lib_ring
  | inr hg =>
    have hlt : k < m := Nat.lt_of_le_of_ne hg (fun e => h e.symm)
    obtain ⟨j, e⟩ := lt_split hlt
    rw [e, LibBinom.C_gt]; show K.mul K.zero _ = K.zero; lib_ring

end MatId

#print axioms MatId.C_self
#print axioms MatId.mat_I_diag
#print axioms MatId.mat_I_off
