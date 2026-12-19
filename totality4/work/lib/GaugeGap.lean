/-
  lib/GaugeGap.lean — T46 shared library: the area dependence of finite gauge theory on closed surfaces over the
  integers, and the gap bound (lib/Gauge2DFin, lib/GaugeInt).
    area_int     genus g, n + 1 plaquettes of weight Σ_s d_s c_s χ_s:
                 |G|^n Σ_s d_s c_s^(n+1) (m_s²)^g d_s,  m_s = |G| / d_s,  no inverses
    pow_gap      q c ≤ p a  ->  q^n c^n ≤ p^n a^n
    gap_sum      q c_s ≤ p a for every s in a list  ->  q^n Σ_s w_s c_s^n ≤ p^n a^n Σ_s w_s
    s3_cc        convolution rule for S_3, checked
    s3_area      S_3:  6^n (a^(n+1) 36^g + b^(n+1) 36^g + 4 e^(n+1) 9^g) for all integer weights a, b, e
    s3_gap       q b ≤ p a and q e ≤ p a  ->  the sum without the trivial representation, times q^(n+1),
                 is at most p^(n+1) a^(n+1) (36^g + 4 · 9^g)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeInt

namespace LibGaugeGap
open LibSum LibSemi LibGS LibLegSum LibGroupConv LibHeatGroup LibGauge2DFin LibGaugeGenus LibGaugeInt

section Area
variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G) {J : Type} [DecidableEq J] (lr : List J)
  (hlr : ∀ s, s ∈ lr → OneHotK K lr s) (χ : J → G → R) (d m : J → R)
  (cc : ∀ s, s ∈ lr → ∀ r x, K.mul (d s) (conv K Gp els (χ r) (χ s) x)
      = K.mul (indK K (decide (r = s))) (K.mul (sum K (fun _ => K.one) els) (χ s x)))
  (C : ∀ s x, conv K Gp els (χ s) (χ s) x = K.mul (m s) (χ s x))
  (A : ∀ s a y, sum K (fun b => χ s (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els = K.mul (m s) (K.mul (χ s a) (χ s y)))

include hlr cc C A in
/-- **Genus g and n + 1 plaquettes, without inverses.** -/
theorem area_int (c : J → R) (g n : Nat) (x : G) : S K Gp els (P K Gp els lr χ d c n) g x
    = K.mul (gp K els n) (sum K (fun s => K.mul (K.mul (d s) (cp K c n s)) (K.mul (ipw K (K.mul (m s) (m s)) g) (χ s x))) lr) := by
  rw [S_congr K Gp els _ _ (disk_pow K Gp els lr hlr χ d cc c n) g, S_smul]
  refine congrArg (K.mul _) ?_
  show S K Gp els (fun y => sum K (fun s => K.mul (K.mul (d s) (cp K c n s)) (χ s y)) lr) g x = _
  rw [S_sum K Gp els (fun s y => K.mul (K.mul (d s) (cp K c n s)) (χ s y)) lr g x]
  exact sum_ext K _ _ (fun s => by rw [S_smul, S_int K Gp els (χ s) (m s) (C s) (A s) g x]) lr

end Area

/-- **Powers of a gap inequality.** -/
theorem pow_gap (p q a c : Nat) (h : q * c ≤ p * a) : ∀ n : Nat, q ^ n * c ^ n ≤ p ^ n * a ^ n
  | 0 => Nat.le_refl _
  | n + 1 =>
    calc q ^ (n + 1) * c ^ (n + 1) = (q ^ n * c ^ n) * (q * c) := by show (q ^ n * q) * (c ^ n * c) = _; lib_nat
      _ ≤ (p ^ n * a ^ n) * (p * a) := Nat.mul_le_mul (pow_gap p q a c h n) h
      _ = p ^ (n + 1) * a ^ (n + 1) := by show _ = (p ^ n * p) * (a ^ n * a); lib_nat

/-- **The gap bound for a sum over labels.** -/
theorem gap_sum {J : Type} (w c : J → Nat) (p q a n : Nat) : ∀ l : List J, (∀ s, s ∈ l → q * c s ≤ p * a) →
    q ^ n * sum natS (fun s => w s * c s ^ n) l ≤ p ^ n * a ^ n * sum natS w l
  | [], _ => Nat.zero_le _
  | s :: l, h => by
    show q ^ n * (w s * c s ^ n + sum natS (fun s => w s * c s ^ n) l) ≤ p ^ n * a ^ n * (w s + sum natS w l)
    calc q ^ n * (w s * c s ^ n + sum natS (fun s => w s * c s ^ n) l)
        = w s * (q ^ n * c s ^ n) + q ^ n * sum natS (fun s => w s * c s ^ n) l := by
          generalize q ^ n = x; generalize c s ^ n = y; generalize sum natS (fun s => w s * c s ^ n) l = z; lib_nat
      _ ≤ w s * (p ^ n * a ^ n) + p ^ n * a ^ n * sum natS w l :=
          Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl _) (pow_gap p q a (c s) (h s (.head _)) n))
            (gap_sum w c p q a n l (fun t ht => h t (.tail _ ht)))
      _ = p ^ n * a ^ n * (w s + sum natS w l) := by
          generalize p ^ n = x; generalize a ^ n = y; generalize sum natS w l = z; lib_nat

/-! ## The symmetric group S_3 -/

theorem s3_cc (s r : Z3) (x : Z3 × Bool) : Zs.mul (dS3 s) (conv Zs S3 eS3 (cS3 r) (cS3 s) x)
    = Zs.mul (indK Zs (decide (r = s))) (Zs.mul (sum Zs (fun _ => Zs.one) eS3) (cS3 s x)) := by
  obtain ⟨a, b⟩ := x; cases s <;> cases r <;> cases a <;> cases b <;> decide

/-- Three natural numbers as weights. -/
def w3 (a b e : Nat) : Z3 → Int | .z => Int.ofNat a | .o => Int.ofNat b | .t => Int.ofNat e

theorem cp_nat (a : Nat) (c : Z3 → Int) (s : Z3) (h : c s = Int.ofNat a) : ∀ n, cp Zs c n s = ((a ^ (n + 1) : Nat) : Int)
  | 0 => h.trans (congrArg Int.ofNat (show a = 1 * a by lib_nat))
  | n + 1 => by
    show cp Zs c n s * c s = _
    rw [cp_nat a c s h n, h]; rfl

/-- **S_3, genus g, n + 1 plaquettes.** -/
theorem s3_area (a b e g n : Nat) : S Zs S3 eS3 (P Zs S3 eS3 [.z, .o, .t] cS3 dS3 (w3 a b e) n) g S3.one
    = ((6 ^ n * (a ^ (n + 1) * 36 ^ g + (b ^ (n + 1) * 36 ^ g + 4 * (e ^ (n + 1) * 9 ^ g))) : Nat) : Int) := by
  have gp6 : ∀ n, gp Zs eS3 n = ((6 ^ n : Nat) : Int) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => show gp Zs eS3 n * 6 = _; rw [ih]; rfl
  rw [area_int Zs S3 eS3 [.z, .o, .t] (fun s _ => by cases s <;> rfl) cS3 dS3 mS3 (fun s _ r x => s3_cc s r x) s3_C s3_A, gp6]
  show _ = ((6 ^ n : Nat) : Int) * ((a ^ (n + 1) * 36 ^ g + (b ^ (n + 1) * 36 ^ g + 4 * (e ^ (n + 1) * 9 ^ g)) : Nat) : Int)
  refine congrArg (Zs.mul ((6 ^ n : Nat) : Int)) ?_
  show 1 * cp Zs (w3 a b e) n .z * (ipw Zs (Int.ofNat 36) g * 1) + (1 * cp Zs (w3 a b e) n .o * (ipw Zs (Int.ofNat 36) g * 1)
    + (2 * cp Zs (w3 a b e) n .t * (ipw Zs (Int.ofNat 9) g * 2) + 0)) = _
  rw [cp_nat a _ .z rfl, cp_nat b _ .o rfl, cp_nat e _ .t rfl, ipw_nat, ipw_nat]
  show _ = ((a ^ (n + 1) : Nat) : Int) * ((36 ^ g : Nat) : Int) + (((b ^ (n + 1) : Nat) : Int) * ((36 ^ g : Nat) : Int)
    + 4 * (((e ^ (n + 1) : Nat) : Int) * ((9 ^ g : Nat) : Int)))
  generalize ((a ^ (n + 1) : Nat) : Int) = x; generalize ((b ^ (n + 1) : Nat) : Int) = y; generalize ((e ^ (n + 1) : Nat) : Int) = z
  generalize ((36 ^ g : Nat) : Int) = u; generalize ((9 ^ g : Nat) : Int) = v
  lib_int

/-- **The nontrivial representations are suppressed by (p / q)^(n+1).** -/
theorem s3_gap (a b e p q g n : Nat) (hb : q * b ≤ p * a) (he : q * e ≤ p * a) :
    q ^ (n + 1) * (b ^ (n + 1) * 36 ^ g + 4 * (e ^ (n + 1) * 9 ^ g)) ≤ p ^ (n + 1) * a ^ (n + 1) * (36 ^ g + 4 * 9 ^ g) :=
  calc q ^ (n + 1) * (b ^ (n + 1) * 36 ^ g + 4 * (e ^ (n + 1) * 9 ^ g))
      = (q ^ (n + 1) * b ^ (n + 1)) * 36 ^ g + (q ^ (n + 1) * e ^ (n + 1)) * (4 * 9 ^ g) := by
        generalize q ^ (n + 1) = x; generalize b ^ (n + 1) = y; generalize e ^ (n + 1) = z
        generalize 36 ^ g = u; generalize 9 ^ g = v; lib_nat
    _ ≤ (p ^ (n + 1) * a ^ (n + 1)) * 36 ^ g + (p ^ (n + 1) * a ^ (n + 1)) * (4 * 9 ^ g) :=
        Nat.add_le_add (Nat.mul_le_mul (pow_gap p q a b hb (n + 1)) (Nat.le_refl _))
          (Nat.mul_le_mul (pow_gap p q a e he (n + 1)) (Nat.le_refl _))
    _ = p ^ (n + 1) * a ^ (n + 1) * (36 ^ g + 4 * 9 ^ g) := by
        generalize p ^ (n + 1) * a ^ (n + 1) = x; generalize 36 ^ g = u; generalize 9 ^ g = v; lib_nat

end LibGaugeGap

#print axioms LibGaugeGap.area_int
#print axioms LibGaugeGap.pow_gap
#print axioms LibGaugeGap.gap_sum
#print axioms LibGaugeGap.s3_cc
#print axioms LibGaugeGap.cp_nat
#print axioms LibGaugeGap.s3_area
#print axioms LibGaugeGap.s3_gap
