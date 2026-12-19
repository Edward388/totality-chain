/-
  lib/GaugeFS.lean — T46 shared library: the Frobenius-Schur theorem over the integers from Dyck's theorem
  (lib/GaugeDyck, lib/GaugeInt).
    zdiv         the integers have no zero divisors
    cube_tri     k k k = m m k  ->  k = 0, k = m or k = - m
    fs_tri       the crosscap eigenvalue κ_s is 0, m_s or - m_s,  m_s = |G| / d_s
    fs_ind       so κ_s = ν m_s with ν = 0, 1 or - 1
    root_count   #{a : a² x = 1} = Σ_s ν_s χ_s(x)
    inv_count    #{a : a² = 1} = Σ_s ν_s d_s
    s3_roots     the case S_3:  1 + sgn + χ_2
    q8_roots     the case Q_8:  the four linear characters minus the character of degree two
    roots_check  spot check: 4 elements with a² = 1 in S_3, 2 in Q_8
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeInt

namespace LibGaugeFS
open LibSum LibSemi LibGS LibLegSum LibGroupConv LibGauge2DFin LibGaugeGenus LibGaugeCross LibGaugeDyck LibGaugeInt

/-- **No zero divisors.** -/
theorem zdiv : ∀ a b : Int, a * b = 0 → a = 0 ∨ b = 0
  | .ofNat 0, _, _ => .inl rfl
  | .ofNat (_ + 1), .ofNat 0, _ => .inr rfl
  | .negSucc _, .ofNat 0, _ => .inr rfl
  | .ofNat (_ + 1), .ofNat (_ + 1), h => nomatch (Int.ofNat.inj h)
  | .ofNat (_ + 1), .negSucc _, h => Int.noConfusion h
  | .negSucc _, .ofNat (_ + 1), h => Int.noConfusion h
  | .negSucc _, .negSucc _, h => nomatch (Int.ofNat.inj h)

theorem sub_zero_eq (a b : Int) (h : a + -b = 0) : a = b :=
  calc a = (a + -b) + b := by lib_int
    _ = b := by rw [h]; lib_int

theorem cancel (c a b : Int) (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have e : c * (a + -b) = 0 := calc c * (a + -b) = c * a + -(c * b) := by lib_int
    _ = 0 := by rw [h]; lib_int
  exact (zdiv _ _ e).elim (fun h => absurd h hc) (sub_zero_eq a b)

/-- **Solutions of the cube equation.** -/
theorem cube_tri (k m : Int) (h : k * k * k = m * m * k) : k = 0 ∨ k = m ∨ k = -m := by
  have e : k * ((k + -m) * (k + m)) = 0 := calc k * ((k + -m) * (k + m)) = k * k * k + -(m * m * k) := by lib_int
    _ = 0 := by rw [h]; lib_int
  refine (zdiv _ _ e).elim .inl (fun h2 => .inr ((zdiv _ _ h2).elim (fun h => .inl (sub_zero_eq k m h)) (fun h => .inr ?_)))
  exact sub_zero_eq k (-m) ((show k + -(-m) = k + m by lib_int).trans h)

section FS
variable {G : Type} (Gp : Grp G) (els : List G) [DecidableEq G] (hall : ∀ z, OneHotK Zs els z)

include hall in
/-- **The eigenvalue of a crosscap is 0, m or - m.** -/
theorem fs_tri (f : G → Int) (m κ d : Int) (hd : d ≠ 0) (f1 : f Gp.one = d)
    (C : ∀ x, conv Zs Gp els f f x = Zs.mul m (f x))
    (A : ∀ a y, sum Zs (fun b => f (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els = Zs.mul m (Zs.mul (f a) (f y)))
    (Q : ∀ y, sum Zs (fun a => f (Gp.mul (Gp.mul a a) y)) els = Zs.mul κ (f y)) : κ = 0 ∨ κ = m ∨ κ = -m := by
  have e := dyck Zs Gp els hall f Gp.one
  rw [Cr_int Zs Gp els f κ Q 3, Cr_congr Zs Gp els _ _ (S_int Zs Gp els f m C A 1) 1, Cr_smul, Cr_int Zs Gp els f κ Q 1, f1] at e
  have e' : 1 * κ * κ * κ * d = 1 * (m * m) * (1 * κ * d) := e
  refine cube_tri κ m (cancel d _ _ hd ?_)
  calc d * (κ * κ * κ) = 1 * κ * κ * κ * d := by lib_int
    _ = 1 * (m * m) * (1 * κ * d) := e'
    _ = d * (m * m * κ) := by lib_int

include hall in
/-- **The indicator: κ = ν m with ν = 0, 1 or - 1.** -/
theorem fs_ind (f : G → Int) (m κ d : Int) (hd : d ≠ 0) (f1 : f Gp.one = d)
    (C : ∀ x, conv Zs Gp els f f x = Zs.mul m (f x))
    (A : ∀ a y, sum Zs (fun b => f (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els = Zs.mul m (Zs.mul (f a) (f y)))
    (Q : ∀ y, sum Zs (fun a => f (Gp.mul (Gp.mul a a) y)) els = Zs.mul κ (f y)) :
    ∃ ν : Int, κ = ν * m ∧ (ν = 0 ∨ ν = 1 ∨ ν = -1) := by
  rcases fs_tri Gp els hall f m κ d hd f1 C A Q with h | h | h
  · exact ⟨0, h.trans (by lib_int), .inl rfl⟩
  · exact ⟨1, h.trans (by lib_int), .inr (.inl rfl)⟩
  · exact ⟨-1, h.trans (by lib_int), .inr (.inr rfl)⟩

variable {J : Type} (lr : List J) (χ : J → G → Int) (d m κ ν : J → Int)
  (Q : ∀ s y, sum Zs (fun a => χ s (Gp.mul (Gp.mul a a) y)) els = Zs.mul (κ s) (χ s y))
  (reg : ∀ x, sum Zs (fun s => Zs.mul (d s) (χ s x)) lr = Zs.mul (sum Zs (fun _ => Zs.one) els) (indK Zs (decide (x = Gp.one))))
  (hm : ∀ s, d s * m s = sum Zs (fun _ => Zs.one) els) (hκ : ∀ s, κ s = ν s * m s) (hN : sum Zs (fun _ => Zs.one) els ≠ 0)

include Q reg hm hκ hN in
/-- **Number of solutions of a² x = 1.** -/
theorem root_count (x : G) : sum Zs (fun a => dlt Zs Gp (Gp.mul (Gp.mul a a) x)) els = sum Zs (fun s => Zs.mul (ν s) (χ s x)) lr := by
  refine cancel _ _ _ hN ?_
  have rg : ∀ x, sum Zs (fun s => Zs.mul (d s) (χ s x)) lr = Zs.mul (sum Zs (fun _ => Zs.one) els) (dlt Zs Gp x) := reg
  have e : Zs.mul (sum Zs (fun _ => Zs.one) els) (Cr Zs Gp els (dlt Zs Gp) 1 x)
      = sum Zs (fun s => Zs.mul (sum Zs (fun _ => Zs.one) els) (Zs.mul (ν s) (χ s x))) lr := by
    rw [← Cr_smul, Cr_congr Zs Gp els _ _ (fun x => (rg x).symm) 1, Cr_sum Zs Gp els (fun s x => Zs.mul (d s) (χ s x)) lr 1]
    exact sum_ext Zs _ _ (fun s => by
      rw [Cr_smul, Cr_int Zs Gp els (χ s) (κ s) (Q s) 1, hκ, ← hm s]
      show d s * (1 * (ν s * m s) * χ s x) = d s * m s * (ν s * χ s x)
      generalize d s = a; generalize ν s = b; generalize m s = c; generalize χ s x = y
      lib_int) lr
  exact e.trans (mul_sum Zs _ _ lr).symm

include Q reg hm hκ hN in
/-- **Number of elements with a² = 1.** -/
theorem inv_count (h1 : ∀ s, χ s Gp.one = d s) :
    sum Zs (fun a => dlt Zs Gp (Gp.mul a a)) els = sum Zs (fun s => Zs.mul (ν s) (d s)) lr := by
  have e := root_count Gp els lr χ d m κ ν Q reg hm hκ hN Gp.one
  rw [sum_ext Zs _ _ (fun s => by rw [h1]) lr, sum_ext Zs _ _ (fun a => by rw [Gp.mul_one]) els] at e
  exact e

end FS

/-- **Square roots in S_3.** -/
theorem s3_roots (x : Z3 × Bool) : sum Zs (fun a => dlt Zs S3 (S3.mul (S3.mul a a) x)) eS3
    = sum Zs (fun s => Zs.mul 1 (cS3 s x)) [.z, .o, .t] :=
  root_count S3 eS3 [.z, .o, .t] cS3 dS3 mS3 mS3 (fun _ => 1) s3_Q s3_reg
    (fun s => by cases s <;> decide) (fun s => by cases s <;> decide) (by decide) x

/-- The indicators of Q_8. -/
def nQ8 : Option (Bool × Bool) → Int | some _ => 1 | none => -1

/-- **Square roots in Q_8.** -/
theorem q8_roots (x : Bool × Bool × Bool) : sum Zs (fun a => dlt Zs Q8 (Q8.mul (Q8.mul a a) x)) eQ8
    = sum Zs (fun s => Zs.mul (nQ8 s) (cQ8 s x)) lQ8 :=
  root_count Q8 eQ8 lQ8 cQ8 dQ8 mQ8 kQ8 nQ8 q8_Q q8_reg
    (fun s => by cases s <;> rfl) (fun s => by cases s <;> rfl) (by decide) x

/-- **Spot check.** -/
theorem roots_check : sum Zs (fun a => dlt Zs S3 (S3.mul a a)) eS3 = 4 ∧ sum Zs (fun a => dlt Zs Q8 (Q8.mul a a)) eQ8 = 2 := by decide

end LibGaugeFS

#print axioms LibGaugeFS.zdiv
#print axioms LibGaugeFS.sub_zero_eq
#print axioms LibGaugeFS.cancel
#print axioms LibGaugeFS.cube_tri
#print axioms LibGaugeFS.fs_tri
#print axioms LibGaugeFS.fs_ind
#print axioms LibGaugeFS.root_count
#print axioms LibGaugeFS.inv_count
#print axioms LibGaugeFS.s3_roots
#print axioms LibGaugeFS.q8_roots
#print axioms LibGaugeFS.roots_check
