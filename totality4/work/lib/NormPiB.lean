/-
  lib/NormPiB.lean — T46 shared library (G1518, theta series of x² + xy + c·y²): multiplication by π = u + vω.

  O = ℤ[ω], ω² = ω − c, N(x + yω) = Nf c x y = x² + xy + c·y² (c = c' + 1, discriminant −(4c − 1)).
    mulO c a b x y    (a + bω)(x + yω) = (ax − c·by, ay + bx + by)
    N_mul             N(αβ) = N(α)N(β)
    conj_mul_1/2      π̄·(π·z) = N(π)·z,  π·(π̄·z) = N(π)·z   (π̄ = (u + v) − vω)
    piB               π ∣ w  as a Boolean test: p ∣ both coordinates of π̄·w
    RZ c' n           #{(x, y) ∈ ℤ² : Nf (c'+1) x y = n}  (box 4(c'+1)n)
    count_pi          N(π) = p > 0:  #{w : N(w) = pn, π ∣ w} = RZ n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormPiA

namespace LibNormPiB
open LibMod LibGcd LibIntBox LibNormPiA

def mulO (c : Nat) (a b x y : Int) : Int × Int := (a * x - (c : Int) * (b * y), a * y + b * x + b * y)

theorem N_mul (c : Nat) (a b x y : Int) : Nf c (mulO c a b x y).1 (mulO c a b x y).2 = Nf c a b * Nf c x y := by
  unfold Nf mulO; dsimp only; lib_int

theorem N_conj (c : Nat) (u v : Int) : Nf c (u + v) (-v) = Nf c u v := by unfold Nf; lib_int

theorem conj_mul_1 (c : Nat) (u v x y : Int) :
    (mulO c (u + v) (-v) (mulO c u v x y).1 (mulO c u v x y).2).1 = Nf c u v * x := by unfold Nf mulO; dsimp only; lib_int
theorem conj_mul_2 (c : Nat) (u v x y : Int) :
    (mulO c (u + v) (-v) (mulO c u v x y).1 (mulO c u v x y).2).2 = Nf c u v * y := by unfold Nf mulO; dsimp only; lib_int
theorem mul_conj_1 (c : Nat) (u v x y : Int) :
    (mulO c u v (mulO c (u + v) (-v) x y).1 (mulO c (u + v) (-v) x y).2).1 = Nf c u v * x := by unfold Nf mulO; dsimp only; lib_int
theorem mul_conj_2 (c : Nat) (u v x y : Int) :
    (mulO c u v (mulO c (u + v) (-v) x y).1 (mulO c (u + v) (-v) x y).2).2 = Nf c u v * y := by unfold Nf mulO; dsimp only; lib_int

theorem mulO_smul_1 (c : Nat) (u v k a b : Int) : (mulO c u v (k * a) (k * b)).1 = k * (mulO c u v a b).1 := by unfold mulO; dsimp only; lib_int
theorem mulO_smul_2 (c : Nat) (u v k a b : Int) : (mulO c u v (k * a) (k * b)).2 = k * (mulO c u v a b).2 := by unfold mulO; dsimp only; lib_int

theorem Nf_smul (c : Nat) (k a b : Int) : Nf c (k * a) (k * b) = k * k * Nf c a b := by unfold Nf; lib_int

def piB (c : Nat) (u v : Int) (p : Nat) (x y : Int) : Bool :=
  dB p (mulO c (u + v) (-v) x y).1 && dB p (mulO c (u + v) (-v) x y).2

def Bx (c' n : Nat) : Nat := 4 * (c' + 1) * n

def RZ (c' n : Nat) : Nat := CntZ (fun x y => ieq (Nf (c' + 1) x y) (n : Int)) (Bx c' n)

theorem and_split {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := LibTwoSqPiQ.and_split h

theorem count_pi (c' : Nat) {u v : Int} {p : Nat} (hp : Nf (c' + 1) u v = (p : Int)) (hp0 : 0 < p) (n : Nat) :
    CntZ (fun x y => ieq (Nf (c' + 1) x y) ((p * n : Nat) : Int) && piB (c' + 1) u v p x y) (Bx c' (p * n)) = RZ c' n := by
  have hpI := natCast_ne hp0
  unfold RZ
  symm
  refine count_bij_Z _ _ _ _ (fun x y => mulO (c' + 1) u v x y)
    (fun x y => (dvI p (mulO (c' + 1) (u + v) (-v) x y).1, dvI p (mulO (c' + 1) (u + v) (-v) x y).2))
    (fun x y _ _ hP => ?_) (fun x y _ _ hQ => ?_)
  · have hn := eq_of_ieq hP
    have hN : Nf (c' + 1) (mulO (c' + 1) u v x y).1 (mulO (c' + 1) u v x y).2 = ((p * n : Nat) : Int) := by
      rw [N_mul, hp, hn]; rfl
    have hb := Nf_bound c' (p * n) _ _ hN
    have e1 := conj_mul_1 (c' + 1) u v x y
    have e2 := conj_mul_2 (c' + 1) u v x y
    rw [hp] at e1 e2
    refine ⟨hb.1, hb.2, ?_, ?_⟩
    · show (ieq (Nf (c' + 1) _ _) _ && (dB p _ && dB p _)) = true
      rw [hN, ieq_self, e1, e2, dB_of hp0 ⟨x, rfl⟩, dB_of hp0 ⟨y, rfl⟩]; rfl
    · show (dvI p (mulO (c' + 1) (u + v) (-v) (mulO (c' + 1) u v x y).1 (mulO (c' + 1) u v x y).2).1,
        dvI p (mulO (c' + 1) (u + v) (-v) (mulO (c' + 1) u v x y).1 (mulO (c' + 1) u v x y).2).2) = (x, y)
      rw [e1, e2, dvI_mul hp0, dvI_mul hp0]
  · obtain ⟨hN, hpi⟩ := and_split hQ
    have hN' := eq_of_ieq hN
    obtain ⟨h1, h2⟩ := and_split hpi
    have a1 := idv_dvI hp0 (dB_true h1)
    have a2 := idv_dvI hp0 (dB_true h2)
    generalize dvI p (mulO (c' + 1) (u + v) (-v) x y).1 = a at a1 ⊢
    generalize dvI p (mulO (c' + 1) (u + v) (-v) x y).2 = b at a2 ⊢
    -- N(a, b) = n
    have hab : Nf (c' + 1) a b = (n : Int) := by
      have e : (p : Int) * ((p : Int) * Nf (c' + 1) a b) = (p : Int) * ((p : Int) * (n : Int)) := by
        rw [show (p : Int) * ((p : Int) * Nf (c' + 1) a b) = Nf (c' + 1) ((p : Int) * a) ((p : Int) * b) by rw [Nf_smul]; lib_int,
          ← a1, ← a2, N_mul, N_conj, hp, hN']
        show (p : Int) * ((p : Int) * (n : Int)) = _; rfl
      exact cancel_int hpI (cancel_int hpI e)
    have hb := Nf_bound c' n _ _ hab
    refine ⟨hb.1, hb.2, by show ieq _ _ = true; rw [hab, ieq_self], ?_⟩
    -- π (a, b) = (x, y)
    have m1 : (mulO (c' + 1) u v a b).1 = x := cancel_int hpI (by
      rw [← mulO_smul_1, ← a1, ← a2, mul_conj_1, hp])
    have m2 : (mulO (c' + 1) u v a b).2 = y := cancel_int hpI (by
      rw [← mulO_smul_2, ← a1, ← a2, mul_conj_2, hp])
    show ((mulO (c' + 1) u v a b).1, (mulO (c' + 1) u v a b).2) = (x, y)
    rw [m1, m2]

end LibNormPiB

#print axioms LibNormPiB.N_mul
#print axioms LibNormPiB.N_conj
#print axioms LibNormPiB.conj_mul_1
#print axioms LibNormPiB.conj_mul_2
#print axioms LibNormPiB.mul_conj_1
#print axioms LibNormPiB.mul_conj_2
#print axioms LibNormPiB.mulO_smul_1
#print axioms LibNormPiB.mulO_smul_2
#print axioms LibNormPiB.Nf_smul
#print axioms LibNormPiB.count_pi

#print axioms LibNormPiB.and_split
