/-
  lib/GaugeGenus.lean — T46 shared library: two-dimensional finite gauge theory on closed surfaces of every genus
  (lib/HeatGroup, lib/Gauge2DFin), with the formula for the number of solutions of Π [a_i, b_i] = 1.
  Hypotheses: cc as in lib/HeatGroup and the conjugation average av, derived from the Schur lemma in av_of_schur.
    av_of_schur    d Σ_b χ(b a b⁻¹ y) = |G| χ(a) χ(y) when the only intertwiners are scalars
    S g f x        Σ over a_1, b_1, ..., a_g, b_g of f([a_g, b_g]...[a_1, b_1] x)
    eig            d_s² Σ_(a,b) χ_s([a, b] x) = |G|² χ_s(x)
    S_chr          i_s d_s = 1  ->  S g χ_s = ((|G| i_s)²)^g χ_s
    genus_Z        S g H(c) at 1 is Σ_s d_s² c_s ((|G| i_s)²)^g
    genus_area     n + 1 plaquettes glued in: |G|^n Σ_s d_s² c_s^(n+1) ((|G| i_s)²)^g
    hom_count      |G| S g δ_1 (1) = Σ_s d_s² ((|G| i_s)²)^g when Σ_s d_s χ_s = |G| δ_1
    genus_check    spot check
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Gauge2DFin

namespace LibGaugeGenus
open LibSum LibSemi LibGS LibLegSum LibSchur LibSchurTrace LibRepOps LibGroupConv LibCharConv LibCharPlanch LibHeatGroup LibGauge2DFin

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G)

section Rep
variable [DecidableEq G] {ι : Type} [DecidableEq ι] (hall : ∀ z, OneHotK K els z) (l : List ι)
  (hl : ∀ a, a ∈ l → OneHotK K l a) (ρ : G → ι → ι → R)
  (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K l (ρ g) (ρ h) i j)
  (h1 : ∀ a b, ρ Gp.one a b = indK K (decide (a = b)))

include hall hl hρ h1 in
/-- **Average over a conjugacy class, from the Schur lemma.** -/
theorem av_of_schur
    (scal : ∀ T : ι → ι → R, (∀ h i m, mm K l (ρ h) T i m = mm K l T (ρ h) i m) →
      ∃ c : R, ∀ i m, T i m = K.mul c (indK K (decide (i = m)))) (a y : G) :
    K.mul (sum K (fun _ => K.one) l) (sum K (fun b => chr K l (ρ (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y))) els)
      = K.mul (sum K (fun _ => K.one) els) (K.mul (chr K l (ρ a)) (chr K l (ρ y))) := by
  have hρ' := hρ
  obtain ⟨c, hc⟩ := scal (avg K Gp els l l ρ ρ (ρ a))
    (fun h i m => avg_intertwine K Gp els hall l l ρ ρ hρ hρ' (ρ a) h i m)
  have htr : K.mul (sum K (fun _ => K.one) l) c = K.mul (sum K (fun _ => K.one) els) (chr K l (ρ a)) := by
    have e1 := chr_avg K Gp els l hl ρ hρ h1 (ρ a)
    rw [sum_const_mul K _ els] at e1
    rw [← e1]
    have e2 : chr K l (avg K Gp els l l ρ ρ (ρ a)) = sum K (fun i => K.mul c (indK K (decide (i = i)))) l :=
      sum_ext K _ _ (fun i => hc i i) l
    rw [e2, K.mul_comm, mul_sum]
    exact sum_ext K _ _ (fun i => by rw [decide_eq_true (rfl : i = i)]; rfl) l
  have one : ∀ b i, ρ (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y) i i
      = sum K (fun k => K.mul (mm K l (ρ b) (mm K l (ρ a) (ρ (Gp.inv b))) i k) (ρ y k i)) l := fun b i => by
    rw [hρ]
    refine sum_ext K _ _ (fun k => ?_) l
    rw [Gp.assoc, hρ]
    exact congrArg (K.mul · (ρ y k i)) (mm_congr K l _ _ _ _ (fun _ _ => rfl) (fun u v => hρ a (Gp.inv b) u v) i k)
  have tot : sum K (fun b => chr K l (ρ (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y))) els = K.mul c (chr K l (ρ y)) := by
    show sum K (fun b => sum K (fun i => ρ _ i i) l) els = _
    rw [sum_swap]
    show _ = K.mul c (sum K (fun i => ρ y i i) l)
    rw [mul_sum]
    refine sum_ext_mem K _ _ l (fun i hi => ?_)
    rw [sum_ext K _ _ (fun b => one b i) els, sum_swap,
      sum_ext K _ (fun k => K.mul (indK K (decide (k = i))) (K.mul c (ρ y k i))) (fun k => by
        rw [← sum_mul]
        show K.mul (avg K Gp els l l ρ ρ (ρ a) i k) (ρ y k i) = _
        rw [hc i k, indK_symm K i k, K.mul_comm c, K.mul_assoc]) l]
    exact pickK K l i (hl i hi) (fun k => K.mul c (ρ y k i))
  rw [tot, ← K.mul_assoc, htr, K.mul_assoc]

end Rep

/-- Σ over g pairs (a, b) of f evaluated at the product of their commutators times x. -/
def S (f : G → R) : Nat → G → R
  | 0 => f
  | g + 1 => fun x => sum K (fun a => sum K (fun b => S f g (Gp.mul (Gp.mul (Gp.mul a b) (Gp.inv a)) (Gp.mul (Gp.inv b) x))) els) els

theorem S_congr (f f' : G → R) (h : ∀ x, f x = f' x) : ∀ g x, S K Gp els f g x = S K Gp els f' g x
  | 0, x => h x
  | g + 1, _ => sum_ext K _ _ (fun _ => sum_ext K _ _ (fun _ => S_congr f f' h g _) els) els

theorem S_smul (c : R) (f : G → R) : ∀ g x, S K Gp els (fun y => K.mul c (f y)) g x = K.mul c (S K Gp els f g x)
  | 0, _ => rfl
  | g + 1, x => by
    show sum K _ els = K.mul c (sum K _ els)
    rw [mul_sum]
    exact sum_ext K _ _ (fun a => by rw [mul_sum]; exact sum_ext K _ _ (fun b => S_smul c f g _) els) els

theorem S_sum {J : Type} (F : J → G → R) (lr : List J) : ∀ g x,
    S K Gp els (fun y => sum K (fun s => F s y) lr) g x = sum K (fun s => S K Gp els (F s) g x) lr
  | 0, _ => rfl
  | g + 1, x => by
    show sum K (fun a => sum K (fun b => S K Gp els (fun y => sum K (fun s => F s y) lr) g _) els) els = _
    rw [sum_ext K _ _ (fun a => (sum_ext K _ _ (fun b => S_sum F lr g _) els).trans (sum_swap K _ _ _)) els, sum_swap]
    rfl

/-- Powers. -/
def ipw (x : R) : Nat → R
  | 0 => K.one
  | g + 1 => K.mul (ipw x g) x

section Surface
variable {J : Type} [DecidableEq J] (lr : List J) (hlr : ∀ s, s ∈ lr → OneHotK K lr s)
  (χ : J → G → R) (d : J → R)
  (cc : ∀ s, s ∈ lr → ∀ r x, K.mul (d s) (conv K Gp els (χ r) (χ s) x)
      = K.mul (indK K (decide (r = s))) (K.mul (sum K (fun _ => K.one) els) (χ s x)))
  (av : ∀ s, s ∈ lr → ∀ a y, K.mul (d s) (sum K (fun b => χ s (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els)
      = K.mul (sum K (fun _ => K.one) els) (K.mul (χ s a) (χ s y)))

include cc av in
/-- **One handle, division-free.** -/
theorem eig (s : J) (hs : s ∈ lr) (x : G) : K.mul (d s) (K.mul (d s) (S K Gp els (χ s) 1 x))
    = K.mul (sum K (fun _ => K.one) els) (K.mul (sum K (fun _ => K.one) els) (χ s x)) := by
  have e : K.mul (d s) (S K Gp els (χ s) 1 x) = K.mul (sum K (fun _ => K.one) els) (conv K Gp els (χ s) (χ s) x) := by
    show K.mul (d s) (sum K (fun a => sum K (fun b => χ s (Gp.mul (Gp.mul (Gp.mul a b) (Gp.inv a)) (Gp.mul (Gp.inv b) x))) els) els) = _
    rw [sum_swap, mul_sum, sum_ext K _ _ (fun b => av s hs b (Gp.mul (Gp.inv b) x)) els, ← mul_sum]
    rfl
  rw [e, mul_left_comm', cc s hs s x, decide_eq_true (rfl : s = s)]
  exact congrArg (K.mul _) (K.one_mul _)

variable (iv : J → R) (hi : ∀ s, s ∈ lr → K.mul (iv s) (d s) = K.one)

/-- Eigenvalue of a handle: (|G| / d_s)². -/
def lam (s : J) : R := K.mul (K.mul (sum K (fun _ => K.one) els) (iv s)) (K.mul (sum K (fun _ => K.one) els) (iv s))

include cc av hi in
theorem eig_iv (s : J) (hs : s ∈ lr) (x : G) : S K Gp els (χ s) 1 x = K.mul (lam K els iv s) (χ s x) := by
  have e := congrArg (fun z => K.mul (iv s) (K.mul (iv s) z)) (eig K Gp els lr χ d cc av s hs x)
  have c : ∀ z, K.mul (iv s) (K.mul (d s) z) = z := fun z => by rw [← K.mul_assoc, hi s hs, K.one_mul]
  have e' : K.mul (iv s) (K.mul (iv s) (K.mul (d s) (K.mul (d s) (S K Gp els (χ s) 1 x))))
      = K.mul (iv s) (K.mul (iv s) (K.mul (sum K (fun _ => K.one) els) (K.mul (sum K (fun _ => K.one) els) (χ s x)))) := e
  rw [c, c] at e'
  rw [e']
  unfold lam
  generalize sum K (fun _ => K.one) els = N; generalize iv s = i; generalize χ s x = z
  rw [mul_left_comm' K i N, mul_left_comm' K i N, mul_left_comm' K i N, mul_left_comm' K i N, K.mul_assoc, K.mul_assoc, K.mul_assoc, mul_left_comm' K i N]

include cc av hi in
/-- **Characters are eigenfunctions of g handles.** -/
theorem S_chr (s : J) (hs : s ∈ lr) : ∀ g x, S K Gp els (χ s) g x = K.mul (ipw K (lam K els iv s) g) (χ s x)
  | 0, x => (K.one_mul _).symm
  | g + 1, x => by
    show sum K (fun a => sum K (fun b => S K Gp els (χ s) g _) els) els = _
    rw [sum_ext K _ _ (fun a => (sum_ext K _ _ (fun b => S_chr s hs g _) els).trans (mul_sum K _ _ els).symm) els, ← mul_sum]
    have e := eig_iv K Gp els lr χ d cc av iv hi s hs x
    exact (congrArg (K.mul _) e).trans (K.mul_assoc _ _ _).symm

include cc av hi in
theorem S_H (c : J → R) (g : Nat) (x : G) : S K Gp els (H K lr χ d c) g x
    = sum K (fun s => K.mul (K.mul (d s) (c s)) (K.mul (ipw K (lam K els iv s) g) (χ s x))) lr := by
  show S K Gp els (fun y => sum K (fun s => K.mul (K.mul (d s) (c s)) (χ s y)) lr) g x = _
  rw [S_sum K Gp els (fun s y => K.mul (K.mul (d s) (c s)) (χ s y)) lr g x]
  exact sum_ext_mem K _ _ lr (fun s hs => by rw [S_smul, S_chr K Gp els lr χ d cc av iv hi s hs])

include cc av hi in
/-- **Partition function of the closed surface of genus g with one plaquette.** -/
theorem genus_Z (h1 : ∀ r, χ r Gp.one = d r) (c : J → R) (g : Nat) : S K Gp els (H K lr χ d c) g Gp.one
    = sum K (fun s => K.mul (K.mul (d s) (d s)) (K.mul (c s) (ipw K (lam K els iv s) g))) lr := by
  rw [S_H K Gp els lr χ d cc av iv hi c g Gp.one]
  exact sum_ext K _ _ (fun s => by
    rw [h1]; generalize ipw K (lam K els iv s) g = p
    rw [K.mul_comm p (d s), ← K.mul_assoc, K.mul_assoc (d s) (c s) (d s), K.mul_comm (c s) (d s), ← K.mul_assoc, K.mul_assoc]) lr

include hlr cc av hi in
/-- **Genus g and n + 1 plaquettes.** -/
theorem genus_area (h1 : ∀ r, χ r Gp.one = d r) (c : J → R) (g n : Nat) : S K Gp els (P K Gp els lr χ d c n) g Gp.one
    = K.mul (gp K els n) (sum K (fun s => K.mul (K.mul (d s) (d s)) (K.mul (cp K c n s) (ipw K (lam K els iv s) g))) lr) := by
  rw [S_congr K Gp els _ _ (disk_pow K Gp els lr hlr χ d cc c n) g, S_smul, genus_Z K Gp els lr χ d cc av iv hi h1]

include cc av hi in
/-- **Number of solutions of Π [a_i, b_i] = 1.** -/
theorem hom_count [DecidableEq G] (h1 : ∀ r, χ r Gp.one = d r)
    (reg : ∀ x, sum K (fun s => K.mul (d s) (χ s x)) lr = K.mul (sum K (fun _ => K.one) els) (indK K (decide (x = Gp.one)))) (g : Nat) :
    K.mul (sum K (fun _ => K.one) els) (S K Gp els (fun x => indK K (decide (x = Gp.one))) g Gp.one)
      = sum K (fun s => K.mul (K.mul (d s) (d s)) (ipw K (lam K els iv s) g)) lr := by
  rw [← S_smul, S_congr K Gp els _ (H K lr χ d (fun _ => K.one)) (fun x => by
      rw [← reg x]; exact sum_ext K _ _ (fun s => by
        show _ = K.mul (K.mul (d s) K.one) (χ s x); rw [K.mul_comm (d s) K.one, K.one_mul]) lr) g,
    genus_Z K Gp els lr χ d cc av iv hi h1]
  exact sum_ext K _ _ (fun s => by rw [K.one_mul]) lr

end Surface

/-- The group of order two. -/
def two : Grp Bool where
  mul := xor
  inv := fun a => a
  one := false
  assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl

/-- **Spot check: 16 = 2^4 solutions for genus 2 in the group of order two.** -/
theorem genus_check : S natS two [true, false] (fun x => indK natS (decide (x = false))) 2 false = 16 := by decide

end LibGaugeGenus

#print axioms LibGaugeGenus.av_of_schur
#print axioms LibGaugeGenus.S_congr
#print axioms LibGaugeGenus.S_smul
#print axioms LibGaugeGenus.S_sum
#print axioms LibGaugeGenus.eig
#print axioms LibGaugeGenus.eig_iv
#print axioms LibGaugeGenus.S_chr
#print axioms LibGaugeGenus.S_H
#print axioms LibGaugeGenus.genus_Z
#print axioms LibGaugeGenus.genus_area
#print axioms LibGaugeGenus.hom_count
#print axioms LibGaugeGenus.genus_check
