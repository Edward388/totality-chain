/-
  lang/HeckeEig — T50: generic pieces for the Hecke-eigenform statement at every n prime to the level.
    bez_pow     s p + t m = 1 ⇒ s' p^k + t' m = 1
    nd, not_div  p^k is never a multiple of d when u p + v d = 1 (d > 1)
    succ_pow    (q + 1)^k = a + 1
    lift2       a prime-power recursion c(q^(j+2)) = A c(q^(j+1)) − B c(q^j) lifts to c(q^j m) when c(q^j m) = c(q^j) c(m)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.HeckePrime

namespace HeckeEig

open DetChain LibInt

theorem bez_pow (p : Nat) (m s t : Int) (h : s * Int.ofNat p + t * m = 1) :
    ∀ k : Nat, ∃ s' t' : Int, s' * Int.ofNat (p ^ k) + t' * m = 1
  | 0 => ⟨1, 0, by show (1 : Int) * 1 + 0 * m = 1; lib_int⟩
  | k + 1 => by
    obtain ⟨a, b, hab⟩ := bez_pow p m s t h k
    refine ⟨a * s, a * t * Int.ofNat (p ^ k) + b * s * Int.ofNat p + b * t * m, ?_⟩
    show a * s * (Int.ofNat (p ^ k) * Int.ofNat p) + (a * t * Int.ofNat (p ^ k) + b * s * Int.ofNat p + b * t * m) * m = 1
    calc a * s * (Int.ofNat (p ^ k) * Int.ofNat p) + (a * t * Int.ofNat (p ^ k) + b * s * Int.ofNat p + b * t * m) * m
        = (a * Int.ofNat (p ^ k) + b * m) * (s * Int.ofNat p + t * m) := by lib_int
      _ = 1 := by rw [hab, h]; rfl

/-- D·K = r with 0 < r < D is impossible. -/
theorem nd (D r : Nat) (K : Int) (h : Int.ofNat D * K = Int.ofNat r) (h0 : 0 < r) (hr : r < D) : False := by
  cases D with
  | zero => exact Nat.not_lt_zero _ hr
  | succ D' =>
    cases K with
    | ofNat k =>
      have hk : (D' + 1) * k = r := Int.ofNat.inj h
      cases k with
      | zero => exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le h0 (Nat.le_of_eq (hk.symm.trans (Nat.mul_zero _))))
      | succ j => exact Nat.lt_irrefl r (Nat.lt_of_lt_of_le hr (Nat.le_trans (Nat.le_add_left (D' + 1) ((D' + 1) * j)) (Nat.le_of_eq hk)))
    | negSucc j =>
      have : Int.ofNat (D' + 1) * Int.negSucc j = Int.negSucc ((D' + 1) * j + D') := by
        show Int.negOfNat ((D' + 1) * (j + 1)) = _
        show Int.negOfNat ((D' + 1) * j + D' + 1) = _
        rfl
      rw [this] at h; exact Int.noConfusion h

theorem not_div (p d : Nat) (u v : Int) (huv : u * Int.ofNat p + v * Int.ofNat d = 1) (hd : 1 < d) (k : Nat) (K : Int) :
    Int.ofNat (p ^ k) ≠ Int.ofNat d * K := fun e => by
  obtain ⟨a, b, hab⟩ := bez_pow p (Int.ofNat d) u v huv k
  rw [e] at hab
  exact nd d 1 (a * K + b) ((show Int.ofNat d * (a * K + b) = a * (Int.ofNat d * K) + b * Int.ofNat d by lib_int).trans hab) (Nat.zero_lt_succ 0) hd

theorem succ_pow (q : Nat) : ∀ k : Nat, ∃ a : Nat, (q + 1) ^ k = a + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨a, ha⟩ := succ_pow q k
    exact ⟨a * (q + 1) + q, by show (q + 1) ^ k * (q + 1) = _; rw [ha]; lib_nat⟩

variable {R : Type} (Rg : CRing R)

/-- **Lifting a prime-power recursion through multiplicativity.** -/
theorem lift2 (c : Nat → R) (q m : Nat) (hmul : ∀ j, c (q ^ j * m) = Rg.mul (c (q ^ j)) (c m)) (A B : R)
    (hrec : ∀ j, c (q ^ (j + 2)) = Rg.add (Rg.mul A (c (q ^ (j + 1)))) (Rg.neg (Rg.mul B (c (q ^ j))))) (j : Nat) :
    c (q ^ (j + 2) * m) = Rg.add (Rg.mul A (c (q ^ (j + 1) * m))) (Rg.neg (Rg.mul B (c (q ^ j * m)))) := by
  rw [hmul, hmul, hmul, hrec]; lib_ring

end HeckeEig

#print axioms HeckeEig.bez_pow
#print axioms HeckeEig.nd
#print axioms HeckeEig.not_div
#print axioms HeckeEig.succ_pow
#print axioms HeckeEig.lift2
