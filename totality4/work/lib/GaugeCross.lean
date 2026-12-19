/-
  lib/GaugeCross.lean — T46 shared library: two-dimensional finite gauge theory on non-orientable closed surfaces and
  the number of solutions of a_1² ... a_k² = 1 (lib/GaugeGenus).
    sq_of_schur    d Σ_a χ(a a y) = (Σ_a χ(a a)) χ(y) when the only intertwiners are scalars
    Cr f k x       Σ over a_1, ..., a_k of f(a_k² ... a_1² x)
    Cr_chr         Cr χ_s k = (i_s Σ_a χ_s(a a))^k χ_s       (i_s d_s = 1)
    cross_Z        k crosscaps, one plaquette of weight H(c):  Σ_s d_s² c_s κ_s^k,  κ_s = i_s Σ_a χ_s(a a)
    cross_area     n + 1 plaquettes:  |G|^n Σ_s d_s² c_s^(n+1) κ_s^k
    cross_genus    g handles and k crosscaps:  Σ_s d_s² c_s λ_s^g κ_s^k
    sq_count       |G| #{a_1² ... a_k² = 1} = Σ_s d_s² κ_s^k
    cross_check    spot check
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeGenus

namespace LibGaugeCross
open LibSum LibSemi LibGS LibLegSum LibSchur LibSchurTrace LibRepOps LibGroupConv LibCharConv LibHeatGroup LibGauge2DFin LibGaugeGenus

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G)

section Rep
variable [DecidableEq G] {ι : Type} [DecidableEq ι] (hall : ∀ z, OneHotK K els z) (l : List ι)
  (hl : ∀ a, a ∈ l → OneHotK K l a) (ρ : G → ι → ι → R)
  (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K l (ρ g) (ρ h) i j)

include hall hl hρ in
/-- **Sum over squares, from the Schur lemma.** -/
theorem sq_of_schur
    (scal : ∀ T : ι → ι → R, (∀ h i m, mm K l (ρ h) T i m = mm K l T (ρ h) i m) →
      ∃ c : R, ∀ i m, T i m = K.mul c (indK K (decide (i = m)))) (y : G) :
    K.mul (sum K (fun _ => K.one) l) (sum K (fun a => chr K l (ρ (Gp.mul (Gp.mul a a) y))) els)
      = K.mul (sum K (fun a => chr K l (ρ (Gp.mul a a))) els) (chr K l (ρ y)) := by
  have back : ∀ h a : G, Gp.mul (Gp.mul (Gp.inv h) (Gp.mul (Gp.mul h a) (Gp.inv h))) h = a := fun h a => by
    rw [Gp.assoc, Gp.assoc, Gp.inv_mul, Gp.mul_one, ← Gp.assoc, Gp.inv_mul, Gp.one_mul]
  have forth : ∀ h a : G, Gp.mul (Gp.mul h (Gp.mul (Gp.mul (Gp.inv h) a) h)) (Gp.inv h) = a := fun h a => by
    rw [← Gp.assoc h, ← Gp.assoc h, Gp.mul_inv, Gp.one_mul, Gp.assoc, Gp.mul_inv, Gp.mul_one]
  have sqc : ∀ h a : G, Gp.mul (Gp.mul (Gp.mul (Gp.mul h a) (Gp.inv h)) (Gp.mul (Gp.mul h a) (Gp.inv h))) h = Gp.mul h (Gp.mul a a) := fun h a => by
    rw [Gp.assoc, Gp.assoc (Gp.mul h a) (Gp.inv h) h, Gp.inv_mul, Gp.mul_one, Gp.assoc (Gp.mul h a), ← Gp.assoc (Gp.inv h),
      Gp.inv_mul, Gp.one_mul, Gp.assoc]
  obtain ⟨c, hc⟩ := scal (fun i m => sum K (fun a => ρ (Gp.mul a a) i m) els) (fun h i m => by
    rw [mm_sum_right, mm_sum_left, sum_ext K _ _ (fun a => (hρ h (Gp.mul a a) i m).symm) els,
      sum_ext K (fun a => mm K l (ρ (Gp.mul a a)) (ρ h) i m) _ (fun a => (hρ (Gp.mul a a) h i m).symm) els,
      ← reindex_bij K els hall (fun a => Gp.mul (Gp.mul h a) (Gp.inv h)) (fun a => Gp.mul (Gp.mul (Gp.inv h) a) h)
        (fun a => forth h a) (fun a => back h a) (fun a => ρ (Gp.mul (Gp.mul a a) h) i m)]
    exact sum_ext K _ _ (fun a => by rw [sqc h a]) els)
  have htr : K.mul (sum K (fun _ => K.one) l) c = sum K (fun a => chr K l (ρ (Gp.mul a a))) els := by
    show _ = sum K (fun a => sum K (fun i => ρ (Gp.mul a a) i i) l) els
    rw [sum_swap, sum_ext K _ _ (fun i => hc i i) l, K.mul_comm, mul_sum]
    exact sum_ext K _ _ (fun i => by rw [decide_eq_true (rfl : i = i)]; rfl) l
  have tot : sum K (fun a => chr K l (ρ (Gp.mul (Gp.mul a a) y))) els = K.mul c (chr K l (ρ y)) := by
    show sum K (fun a => sum K (fun i => ρ _ i i) l) els = K.mul c (sum K (fun i => ρ y i i) l)
    rw [sum_swap, mul_sum]
    refine sum_ext_mem K _ _ l (fun i hi => ?_)
    rw [sum_ext K _ _ (fun a => hρ (Gp.mul a a) y i i) els, ← mm_sum_left]
    show sum K (fun k => K.mul (sum K (fun a => ρ (Gp.mul a a) i k) els) (ρ y k i)) l = _
    rw [sum_ext K _ (fun k => K.mul (indK K (decide (k = i))) (K.mul c (ρ y k i))) (fun k => by
        rw [hc i k, indK_symm K i k, K.mul_comm c, K.mul_assoc]) l]
    exact pickK K l i (hl i hi) (fun k => K.mul c (ρ y k i))
  rw [tot, ← K.mul_assoc, htr]

end Rep

/-- Σ over k elements of f evaluated at the product of their squares times x. -/
def Cr (f : G → R) : Nat → G → R
  | 0 => f
  | k + 1 => fun x => sum K (fun a => Cr f k (Gp.mul (Gp.mul a a) x)) els

theorem Cr_congr (f f' : G → R) (h : ∀ x, f x = f' x) : ∀ k x, Cr K Gp els f k x = Cr K Gp els f' k x
  | 0, x => h x
  | k + 1, _ => sum_ext K _ _ (fun _ => Cr_congr f f' h k _) els

theorem Cr_smul (c : R) (f : G → R) : ∀ k x, Cr K Gp els (fun y => K.mul c (f y)) k x = K.mul c (Cr K Gp els f k x)
  | 0, _ => rfl
  | k + 1, x => by
    show sum K _ els = K.mul c (sum K _ els)
    rw [mul_sum]; exact sum_ext K _ _ (fun a => Cr_smul c f k _) els

theorem Cr_sum {J : Type} (F : J → G → R) (lr : List J) : ∀ k x,
    Cr K Gp els (fun y => sum K (fun s => F s y) lr) k x = sum K (fun s => Cr K Gp els (F s) k x) lr
  | 0, _ => rfl
  | k + 1, x => by
    show sum K (fun a => Cr K Gp els (fun y => sum K (fun s => F s y) lr) k _) els = _
    rw [sum_ext K _ _ (fun a => Cr_sum F lr k _) els, sum_swap]; rfl

section Surface
variable {J : Type} [DecidableEq J] (lr : List J) (hlr : ∀ s, s ∈ lr → OneHotK K lr s)
  (χ : J → G → R) (d : J → R)
  (cc : ∀ s, s ∈ lr → ∀ r x, K.mul (d s) (conv K Gp els (χ r) (χ s) x)
      = K.mul (indK K (decide (r = s))) (K.mul (sum K (fun _ => K.one) els) (χ s x)))
  (av : ∀ s, s ∈ lr → ∀ a y, K.mul (d s) (sum K (fun b => χ s (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els)
      = K.mul (sum K (fun _ => K.one) els) (K.mul (χ s a) (χ s y)))
  (sq : ∀ s, s ∈ lr → ∀ y, K.mul (d s) (sum K (fun a => χ s (Gp.mul (Gp.mul a a) y)) els)
      = K.mul (sum K (fun a => χ s (Gp.mul a a)) els) (χ s y))
  (iv : J → R) (hi : ∀ s, s ∈ lr → K.mul (iv s) (d s) = K.one)

/-- Eigenvalue of a crosscap. -/
def kap (s : J) : R := K.mul (iv s) (sum K (fun a => χ s (Gp.mul a a)) els)

include sq hi in
omit [DecidableEq J] in
/-- **Characters are eigenfunctions of k crosscaps.** -/
theorem Cr_chr (s : J) (hs : s ∈ lr) : ∀ k x, Cr K Gp els (χ s) k x = K.mul (ipw K (kap K Gp els χ iv s) k) (χ s x)
  | 0, x => (K.one_mul _).symm
  | k + 1, x => by
    show sum K (fun a => Cr K Gp els (χ s) k _) els = _
    rw [sum_ext K _ _ (fun a => Cr_chr s hs k _) els, ← mul_sum]
    have e : sum K (fun a => χ s (Gp.mul (Gp.mul a a) x)) els = K.mul (kap K Gp els χ iv s) (χ s x) := by
      have h := congrArg (K.mul (iv s)) (sq s hs x)
      rw [← K.mul_assoc, hi s hs, K.one_mul, ← K.mul_assoc] at h; exact h
    rw [e]; exact (K.mul_assoc _ _ _).symm

include sq hi in
omit [DecidableEq J] in
theorem Cr_H (c : J → R) (k : Nat) (x : G) : Cr K Gp els (H K lr χ d c) k x
    = sum K (fun s => K.mul (K.mul (d s) (c s)) (K.mul (ipw K (kap K Gp els χ iv s) k) (χ s x))) lr := by
  show Cr K Gp els (fun y => sum K (fun s => K.mul (K.mul (d s) (c s)) (χ s y)) lr) k x = _
  rw [Cr_sum K Gp els (fun s y => K.mul (K.mul (d s) (c s)) (χ s y)) lr k x]
  exact sum_ext_mem K _ _ lr (fun s hs => by rw [Cr_smul, Cr_chr K Gp els lr χ d sq iv hi s hs])

include sq hi in
omit [DecidableEq J] in
/-- **Non-orientable surface with k crosscaps and one plaquette.** -/
theorem cross_Z (h1 : ∀ r, χ r Gp.one = d r) (c : J → R) (k : Nat) : Cr K Gp els (H K lr χ d c) k Gp.one
    = sum K (fun s => K.mul (K.mul (d s) (d s)) (K.mul (c s) (ipw K (kap K Gp els χ iv s) k))) lr := by
  rw [Cr_H K Gp els lr χ d sq iv hi c k Gp.one]
  exact sum_ext K _ _ (fun s => by
    rw [h1]; generalize ipw K (kap K Gp els χ iv s) k = p
    rw [K.mul_comm p (d s), mul4]) lr

include hlr cc sq hi in
/-- **k crosscaps and n + 1 plaquettes.** -/
theorem cross_area (h1 : ∀ r, χ r Gp.one = d r) (c : J → R) (k n : Nat) : Cr K Gp els (P K Gp els lr χ d c n) k Gp.one
    = K.mul (gp K els n) (sum K (fun s => K.mul (K.mul (d s) (d s)) (K.mul (cp K c n s) (ipw K (kap K Gp els χ iv s) k))) lr) := by
  rw [Cr_congr K Gp els _ _ (disk_pow K Gp els lr hlr χ d cc c n) k, Cr_smul, cross_Z K Gp els lr χ d sq iv hi h1]

include cc av sq hi in
/-- **g handles and k crosscaps.** -/
theorem cross_genus (h1 : ∀ r, χ r Gp.one = d r) (c : J → R) (g k : Nat) : Cr K Gp els (S K Gp els (H K lr χ d c) g) k Gp.one
    = sum K (fun s => K.mul (K.mul (d s) (d s)) (K.mul (K.mul (c s) (ipw K (lam K els iv s) g)) (ipw K (kap K Gp els χ iv s) k))) lr := by
  rw [Cr_congr K Gp els _ (H K lr χ d (fun s => K.mul (c s) (ipw K (lam K els iv s) g))) (fun x => by
      rw [S_H K Gp els lr χ d cc av iv hi c g x]
      exact sum_ext K _ _ (fun s => by rw [K.mul_assoc, K.mul_assoc, K.mul_assoc]) lr) k,
    cross_Z K Gp els lr χ d sq iv hi h1]

include sq hi in
omit [DecidableEq J] in
/-- **Number of solutions of a_1² ... a_k² = 1.** -/
theorem sq_count [DecidableEq G] (h1 : ∀ r, χ r Gp.one = d r)
    (reg : ∀ x, sum K (fun s => K.mul (d s) (χ s x)) lr = K.mul (sum K (fun _ => K.one) els) (indK K (decide (x = Gp.one)))) (k : Nat) :
    K.mul (sum K (fun _ => K.one) els) (Cr K Gp els (fun x => indK K (decide (x = Gp.one))) k Gp.one)
      = sum K (fun s => K.mul (K.mul (d s) (d s)) (ipw K (kap K Gp els χ iv s) k)) lr := by
  rw [← Cr_smul, Cr_congr K Gp els _ (H K lr χ d (fun _ => K.one)) (fun x => by
      rw [← reg x]; exact sum_ext K _ _ (fun s => by
        show _ = K.mul (K.mul (d s) K.one) (χ s x); rw [K.mul_comm (d s) K.one, K.one_mul]) lr) k,
    cross_Z K Gp els lr χ d sq iv hi h1]
  exact sum_ext K _ _ (fun s => by rw [K.one_mul]) lr

end Surface

/-- **Spot check: 8 = 2^3 solutions for three crosscaps in the group of order two.** -/
theorem cross_check : Cr natS two [true, false] (fun x => indK natS (decide (x = false))) 3 false = 8 := by decide

end LibGaugeCross

#print axioms LibGaugeCross.sq_of_schur
#print axioms LibGaugeCross.Cr_congr
#print axioms LibGaugeCross.Cr_smul
#print axioms LibGaugeCross.Cr_sum
#print axioms LibGaugeCross.Cr_chr
#print axioms LibGaugeCross.Cr_H
#print axioms LibGaugeCross.cross_Z
#print axioms LibGaugeCross.cross_area
#print axioms LibGaugeCross.cross_genus
#print axioms LibGaugeCross.sq_count
#print axioms LibGaugeCross.cross_check
