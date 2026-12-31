/-
  lib/NormP0B.lean — T46 shared library (G1535a, theta series of x² + c·y²): multiplication by π = u + v√−c.

  N0 c x y = x² + c·y² (c = c' + 1), (a + b√−c)(x + y√−c) = (ax − c·by, ay + bx), π̄ = u − v√−c.
    N0_bound          N0 (c'+1) x y = n ⇒ |x|, |y| ≤ n
    N_mul, N_conj, conj_mul_*, mul_conj_*, mulO_smul_*, N0_smul    algebra of ℤ[√−c]
    piB, RZ, count_pi  as in NormPiB: N(π) = p > 0 ⇒ #{w : N(w) = pn, π ∣ w} = RZ n   (box n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormPiB

namespace LibNormP0B
open LibMod LibGcd LibIntBox LibNormPiA

def N0 (c : Nat) (x y : Int) : Int := x * x + (c : Int) * (y * y)

theorem N0_bound (c' n : Nat) (x y : Int) (h : N0 (c' + 1) x y = (n : Int)) :
    x.natAbs ≤ n ∧ y.natAbs ≤ n := by
  have i1 : (n : Int) = ((x.natAbs * x.natAbs + (c' + 1) * (y.natAbs * y.natAbs) : Nat) : Int) := by
    show (n : Int) = ((x.natAbs * x.natAbs : Nat) : Int) + ((c' : Int) + 1) * ((y.natAbs * y.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← h]; rfl
  have n1 := Int.ofNat.inj i1
  refine ⟨?_, ?_⟩
  · rw [n1]; exact Nat.le_trans (le_sq' _) (Nat.le_add_right _ _)
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (le_sq' _) (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))) (Nat.le_add_left _ _)


def mulO (c : Nat) (a b x y : Int) : Int × Int := (a * x - (c : Int) * (b * y), a * y + b * x)

theorem N_mul (c : Nat) (a b x y : Int) : N0 c (mulO c a b x y).1 (mulO c a b x y).2 = N0 c a b * N0 c x y := by
  unfold N0 mulO; dsimp only; lib_int

theorem N_conj (c : Nat) (u v : Int) : N0 c u (-v) = N0 c u v := by unfold N0; lib_int

theorem conj_mul_1 (c : Nat) (u v x y : Int) :
    (mulO c u (-v) (mulO c u v x y).1 (mulO c u v x y).2).1 = N0 c u v * x := by unfold N0 mulO; dsimp only; lib_int
theorem conj_mul_2 (c : Nat) (u v x y : Int) :
    (mulO c u (-v) (mulO c u v x y).1 (mulO c u v x y).2).2 = N0 c u v * y := by unfold N0 mulO; dsimp only; lib_int
theorem mul_conj_1 (c : Nat) (u v x y : Int) :
    (mulO c u v (mulO c u (-v) x y).1 (mulO c u (-v) x y).2).1 = N0 c u v * x := by unfold N0 mulO; dsimp only; lib_int
theorem mul_conj_2 (c : Nat) (u v x y : Int) :
    (mulO c u v (mulO c u (-v) x y).1 (mulO c u (-v) x y).2).2 = N0 c u v * y := by unfold N0 mulO; dsimp only; lib_int

theorem mulO_smul_1 (c : Nat) (u v k a b : Int) : (mulO c u v (k * a) (k * b)).1 = k * (mulO c u v a b).1 := by unfold mulO; dsimp only; lib_int
theorem mulO_smul_2 (c : Nat) (u v k a b : Int) : (mulO c u v (k * a) (k * b)).2 = k * (mulO c u v a b).2 := by unfold mulO; dsimp only; lib_int

theorem N0_smul (c : Nat) (k a b : Int) : N0 c (k * a) (k * b) = k * k * N0 c a b := by unfold N0; lib_int

def piB (c : Nat) (u v : Int) (p : Nat) (x y : Int) : Bool :=
  dB p (mulO c u (-v) x y).1 && dB p (mulO c u (-v) x y).2

def Bx (_c' n : Nat) : Nat := n

def RZ (c' n : Nat) : Nat := CntZ (fun x y => ieq (N0 (c' + 1) x y) (n : Int)) (Bx c' n)

theorem and_split {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := LibTwoSqPiQ.and_split h

theorem count_pi (c' : Nat) {u v : Int} {p : Nat} (hp : N0 (c' + 1) u v = (p : Int)) (hp0 : 0 < p) (n : Nat) :
    CntZ (fun x y => ieq (N0 (c' + 1) x y) ((p * n : Nat) : Int) && piB (c' + 1) u v p x y) (Bx c' (p * n)) = RZ c' n := by
  have hpI := natCast_ne hp0
  unfold RZ
  symm
  refine count_bij_Z _ _ _ _ (fun x y => mulO (c' + 1) u v x y)
    (fun x y => (dvI p (mulO (c' + 1) u (-v) x y).1, dvI p (mulO (c' + 1) u (-v) x y).2))
    (fun x y _ _ hP => ?_) (fun x y _ _ hQ => ?_)
  · have hn := eq_of_ieq hP
    have hN : N0 (c' + 1) (mulO (c' + 1) u v x y).1 (mulO (c' + 1) u v x y).2 = ((p * n : Nat) : Int) := by
      rw [N_mul, hp, hn]; rfl
    have hb := N0_bound c' (p * n) _ _ hN
    have e1 := conj_mul_1 (c' + 1) u v x y
    have e2 := conj_mul_2 (c' + 1) u v x y
    rw [hp] at e1 e2
    refine ⟨hb.1, hb.2, ?_, ?_⟩
    · show (ieq (N0 (c' + 1) _ _) _ && (dB p _ && dB p _)) = true
      rw [hN, ieq_self, e1, e2, dB_of hp0 ⟨x, rfl⟩, dB_of hp0 ⟨y, rfl⟩]; rfl
    · show (dvI p (mulO (c' + 1) u (-v) (mulO (c' + 1) u v x y).1 (mulO (c' + 1) u v x y).2).1,
        dvI p (mulO (c' + 1) u (-v) (mulO (c' + 1) u v x y).1 (mulO (c' + 1) u v x y).2).2) = (x, y)
      rw [e1, e2, dvI_mul hp0, dvI_mul hp0]
  · obtain ⟨hN, hpi⟩ := and_split hQ
    have hN' := eq_of_ieq hN
    obtain ⟨h1, h2⟩ := and_split hpi
    have a1 := idv_dvI hp0 (dB_true h1)
    have a2 := idv_dvI hp0 (dB_true h2)
    generalize dvI p (mulO (c' + 1) u (-v) x y).1 = a at a1 ⊢
    generalize dvI p (mulO (c' + 1) u (-v) x y).2 = b at a2 ⊢
    -- N(a, b) = n
    have hab : N0 (c' + 1) a b = (n : Int) := by
      have e : (p : Int) * ((p : Int) * N0 (c' + 1) a b) = (p : Int) * ((p : Int) * (n : Int)) := by
        rw [show (p : Int) * ((p : Int) * N0 (c' + 1) a b) = N0 (c' + 1) ((p : Int) * a) ((p : Int) * b) by rw [N0_smul]; lib_int,
          ← a1, ← a2, N_mul, N_conj, hp, hN']
        show (p : Int) * ((p : Int) * (n : Int)) = _; rfl
      exact cancel_int hpI (cancel_int hpI e)
    have hb := N0_bound c' n _ _ hab
    refine ⟨hb.1, hb.2, by show ieq _ _ = true; rw [hab, ieq_self], ?_⟩
    -- π (a, b) = (x, y)
    have m1 : (mulO (c' + 1) u v a b).1 = x := cancel_int hpI (by
      rw [← mulO_smul_1, ← a1, ← a2, mul_conj_1, hp])
    have m2 : (mulO (c' + 1) u v a b).2 = y := cancel_int hpI (by
      rw [← mulO_smul_2, ← a1, ← a2, mul_conj_2, hp])
    show ((mulO (c' + 1) u v a b).1, (mulO (c' + 1) u v a b).2) = (x, y)
    rw [m1, m2]

end LibNormP0B

#print axioms LibNormP0B.N0_bound
#print axioms LibNormP0B.N_mul
#print axioms LibNormP0B.N_conj
#print axioms LibNormP0B.conj_mul_1
#print axioms LibNormP0B.conj_mul_2
#print axioms LibNormP0B.mul_conj_1
#print axioms LibNormP0B.mul_conj_2
#print axioms LibNormP0B.mulO_smul_1
#print axioms LibNormP0B.mulO_smul_2
#print axioms LibNormP0B.N0_smul
#print axioms LibNormP0B.count_pi

#print axioms LibNormP0B.and_split
