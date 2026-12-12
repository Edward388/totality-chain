/-
  lib/HeckeMulAr.lean — T46 shared library: the arithmetic behind T_m T_n = T_mn for coprime m, n. A representative
  (A, B, D) of determinant m n splits uniquely as A = A_y A_x, D = D_y D_x with A_x D_x = m, A_y D_y = n, and B is
  matched by a unique pair B_x < D_x, B_y < D_y with A_y B_x + B_y D_x ≡ B mod D (Chinese remainder theorem).
    split_exists, split_canon      the factorization, and A_x = gcd(A, m), A_y = gcd(A, n) for every factorization
    crt_exists, crt_unique         the B-part
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CopDivisors
import lib.HeckeSum

namespace LibHeckeMulAr
open DetChain LibRing LibGamma0 LibGamma0Coset LibCRTList LibCopDiv LibFastGcd

theorem split_exists (m n A D : Nat) (hm : 0 < m) (hn : 0 < n) (hc : cop m n) (hAD : A * D = m * n) :
    ∃ Ax Dx Ay Dy : Nat, Ax * Dx = m ∧ Ay * Dy = n ∧ Ay * Ax = A ∧ Dy * Dx = D := by
  have hA : A = fgcd A m * fgcd A n := split_dvd hm hn hc ⟨D, hAD.symm⟩
  obtain ⟨Dx, hDx⟩ := fgcd_dvd_right A m
  obtain ⟨Dy, hDy⟩ := fgcd_dvd_right A n
  generalize fgcd A m = gm at hA hDx
  generalize fgcd A n = gn at hA hDy
  refine ⟨gm, Dx, gn, Dy, hDx.symm, hDy.symm, by rw [Nat.mul_comm]; exact hA.symm, ?_⟩
  have hApos : 0 < A := by
    cases A with
    | zero =>
      have : m * n = 0 := hAD.symm.trans (Nat.zero_mul D)
      cases m with
      | zero => exact absurd hm (Nat.lt_irrefl 0)
      | succ m' => cases n with
        | zero => exact absurd hn (Nat.lt_irrefl 0)
        | succ n' =>
          rw [show (m' + 1) * (n' + 1) = (m' * n' + m' + n') + 1 by lib_nat] at this
          exact Nat.noConfusion this
    | succ a => exact Nat.succ_le_succ (Nat.zero_le a)
  apply (Nat.eq_of_mul_eq_mul_left hApos _).symm
  calc A * D = m * n := hAD
    _ = (gm * Dx) * (gn * Dy) := by rw [← hDx, ← hDy]
    _ = A * (Dy * Dx) := by rw [hA]; lib_nat

/-- Every factorization has A_x = gcd(A, m) and A_y = gcd(A, n). -/
theorem split_canon (m n Ax Dx Ay Dy : Nat) (hm : 0 < m) (hn : 0 < n) (hc : cop m n)
    (h1 : Ax * Dx = m) (h2 : Ay * Dy = n) : Ax = fgcd (Ay * Ax) m ∧ Ay = fgcd (Ay * Ax) n := by
  have hAx : 0 < Ax := by
    cases Ax with
    | zero => rw [Nat.zero_mul] at h1; rw [← h1] at hm; exact absurd hm (Nat.lt_irrefl 0)
    | succ a => exact Nat.succ_le_succ (Nat.zero_le a)
  have hAy : 0 < Ay := by
    cases Ay with
    | zero => rw [Nat.zero_mul] at h2; rw [← h2] at hn; exact absurd hn (Nat.lt_irrefl 0)
    | succ a => exact Nat.succ_le_succ (Nat.zero_le a)
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm]; exact (gcd_prod_left hm hc ⟨Dx, h1.symm⟩ ⟨Dy, h2.symm⟩ hAx).symm
  · rw [Nat.mul_comm]; exact (gcd_prod_right hn hc ⟨Dx, h1.symm⟩ ⟨Dy, h2.symm⟩ hAy).symm

/-- **Chinese remainder for the B-part**: existence. -/
theorem crt_exists (Ay Dx Dy : Nat) (hDx : 0 < Dx) (hDy : 0 < Dy) (hc : cop Ay Dx) (B : Nat) :
    ∃ Bx By : Nat, Bx < Dx ∧ By < Dy ∧
      dv Z ((Dy * Dx : Nat) : Int) (Z.add (Z.add (Z.mul (Ay : Int) (Bx : Int)) (Z.mul (By : Int) (Dx : Int))) (Z.neg (B : Int))) := by
  obtain ⟨a, b, hab⟩ := LibGcd.coprime_bezout hc
  have hab' : Z.add (Z.mul a (Ay : Int)) (Z.mul b (Dx : Int)) = Z.one := hab
  obtain ⟨k, Bx, hBx, hk⟩ := LibHeckeRep.red_b (Z.mul (B : Int) a) Dx hDx
  obtain ⟨l, By, hBy, hl⟩ := LibHeckeRep.red_b (Z.add (Z.mul (B : Int) b) (Z.neg (Z.mul (Ay : Int) k))) Dy hDy
  refine ⟨Bx, By, hBx, hBy, l, ?_⟩
  rw [Int.natCast_mul, ← hk, ← hl]
  calc _ = Z.add (Z.mul (B : Int) (Z.add (Z.mul a (Ay : Int)) (Z.mul b (Dx : Int))))
        (Z.add (Z.neg (B : Int)) (Z.mul (Z.mul (Dy : Int) (Dx : Int)) l)) := by lib_ring
    _ = Z.mul (Z.mul (Dy : Int) (Dx : Int)) l := by rw [hab']; lib_ring

/-- **Chinese remainder for the B-part**: uniqueness. -/
theorem crt_unique (Ay Dx Dy Bx By Bx' By' : Nat) (hc : cop Ay Dx) (hDx : 0 < Dx)
    (h1 : Bx < Dx) (h1' : Bx' < Dx) (h2 : By < Dy) (h2' : By' < Dy)
    (h : dv Z ((Dy * Dx : Nat) : Int) (Z.add (Z.add (Z.mul (Ay : Int) (Bx : Int)) (Z.mul (By : Int) (Dx : Int)))
      (Z.neg (Z.add (Z.mul (Ay : Int) (Bx' : Int)) (Z.mul (By' : Int) (Dx : Int)))))) : Bx = Bx' ∧ By = By' := by
  obtain ⟨a, b, hab⟩ := LibGcd.coprime_bezout hc
  have hab' : Z.add (Z.mul a (Ay : Int)) (Z.mul b (Dx : Int)) = Z.one := hab
  obtain ⟨t, ht⟩ := h
  rw [Int.natCast_mul] at ht
  have ht' : Z.add (Z.add (Z.mul (Ay : Int) (Bx : Int)) (Z.mul (By : Int) (Dx : Int)))
      (Z.neg (Z.add (Z.mul (Ay : Int) (Bx' : Int)) (Z.mul (By' : Int) (Dx : Int)))) = Z.mul (Z.mul (Dy : Int) (Dx : Int)) t := ht
  have eB : Bx = Bx' := by
    refine diff_zero Dx Bx Bx' h1 h1' ⟨Z.add (Z.mul b (Z.add (Bx : Int) (Z.neg (Bx' : Int))))
      (Z.mul a (Z.add (Z.mul (Dy : Int) t) (Z.add (Z.neg (By : Int)) (By' : Int)))), ?_⟩
    calc Z.add (Bx : Int) (Z.neg (Bx' : Int))
        = Z.add (Z.mul (Z.add (Z.mul a (Ay : Int)) (Z.mul b (Dx : Int))) (Z.add (Bx : Int) (Z.neg (Bx' : Int))))
            (Z.neg (Z.mul a (Z.add (Z.add (Z.add (Z.mul (Ay : Int) (Bx : Int)) (Z.mul (By : Int) (Dx : Int)))
              (Z.neg (Z.add (Z.mul (Ay : Int) (Bx' : Int)) (Z.mul (By' : Int) (Dx : Int)))))
              (Z.neg (Z.mul (Z.mul (Dy : Int) (Dx : Int)) t))))) := by rw [hab', ht']; lib_ring
      _ = _ := by lib_ring
  subst eB
  have hc' : Z.mul (Z.add (By : Int) (Z.neg (By' : Int))) (Dx : Int) = Z.mul (Z.mul (Dy : Int) t) (Dx : Int) := by
    rw [← show Z.add (Z.add (Z.mul (Ay : Int) (Bx : Int)) (Z.mul (By : Int) (Dx : Int)))
      (Z.neg (Z.add (Z.mul (Ay : Int) (Bx : Int)) (Z.mul (By' : Int) (Dx : Int)))) =
      Z.mul (Z.add (By : Int) (Z.neg (By' : Int))) (Dx : Int) by lib_ring, ht']
    lib_ring
  have e2 := LibHeckeSum.cancel 0 Dx hDx _ _ hc'
  exact ⟨rfl, diff_zero Dy By By' h2 h2' ⟨t, e2⟩⟩

end LibHeckeMulAr

#print axioms LibHeckeMulAr.split_exists
#print axioms LibHeckeMulAr.split_canon
#print axioms LibHeckeMulAr.crt_exists
#print axioms LibHeckeMulAr.crt_unique
