/-
  lib/GaugePunct.lean — T46 shared library: surfaces with punctures of prescribed conjugacy class in two-dimensional
  finite gauge theory, and the number of solutions of Π [a_i, b_i] Π x_j = 1 with x_j conjugate to t_j
  (lib/GaugeGenus, lib/GaugeCross).
    Pu f ts x     Σ over b_1, ..., b_n of f(b_n t_n b_n⁻¹ ... b_1 t_1 b_1⁻¹ x)
    Pu_chr        Pu χ_s ts = Π_j (|G| i_s χ_s(t_j)) χ_s
    punct_Z       genus g with the weight H(c):  Σ_s d_s² c_s λ_s^g Π_j (|G| i_s χ_s(t_j))
    punct_count   |G| Pu (S g δ_1) ts (1) = Σ_s d_s² λ_s^g Π_j (|G| i_s χ_s(t_j))
    punct_cross   the same with k crosscaps
    Pu_one        a puncture of the trivial class is a factor |G|
    Pu_conj       a puncture depends only on the conjugacy class
    Pu_swap       punctures commute, for every function f
    punct_check   spot check
  Each puncture is summed over b, so a solution x_j is counted once for each b with b t_j b⁻¹ = x_j.
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeDyck

namespace LibGaugePunct
open LibSum LibSemi LibGS LibLegSum LibRepOps LibGroupConv LibHeatGroup LibGauge2DFin LibGaugeGenus LibGaugeCross LibGaugeDyck

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G)

/-- The conjugate b t b⁻¹. -/
def cj (b t : G) : G := Gp.mul (Gp.mul b t) (Gp.inv b)

/-- Punctures with holonomy conjugate to the entries of a list. -/
def Pu (f : G → R) : List G → G → R
  | [] => f
  | t :: ts => fun x => sum K (fun b => Pu f ts (Gp.mul (cj Gp b t) x)) els

theorem Pu_congr (f f' : G → R) (h : ∀ x, f x = f' x) : ∀ ts x, Pu K Gp els f ts x = Pu K Gp els f' ts x
  | [], x => h x
  | _ :: ts, _ => sum_ext K _ _ (fun _ => Pu_congr f f' h ts _) els

theorem Pu_smul (c : R) (f : G → R) : ∀ ts x, Pu K Gp els (fun y => K.mul c (f y)) ts x = K.mul c (Pu K Gp els f ts x)
  | [], _ => rfl
  | t :: ts, x => by
    show sum K _ els = K.mul c (sum K _ els)
    rw [mul_sum]; exact sum_ext K _ _ (fun _ => Pu_smul c f ts _) els

theorem Pu_sum {J : Type} (F : J → G → R) (lr : List J) : ∀ ts x,
    Pu K Gp els (fun y => sum K (fun s => F s y) lr) ts x = sum K (fun s => Pu K Gp els (F s) ts x) lr
  | [], _ => rfl
  | t :: ts, x => by
    show sum K (fun b => Pu K Gp els (fun y => sum K (fun s => F s y) lr) ts _) els = _
    rw [sum_ext K _ _ (fun _ => Pu_sum F lr ts _) els, sum_swap]; rfl

theorem cj_one (b : G) : cj Gp b Gp.one = Gp.one := by unfold cj; rw [Gp.mul_one, Gp.mul_inv]

theorem cj_cj (b h t : G) : cj Gp b (cj Gp h t) = cj Gp (Gp.mul b h) t := by
  unfold cj; rw [inv_mul_eq, Gp.assoc, Gp.assoc, Gp.assoc, Gp.assoc, Gp.assoc]

/-- **A trivial puncture is a factor |G|.** -/
theorem Pu_one (f : G → R) (ts : List G) (x : G) :
    Pu K Gp els f (Gp.one :: ts) x = K.mul (sum K (fun _ => K.one) els) (Pu K Gp els f ts x) := by
  show sum K (fun b => Pu K Gp els f ts (Gp.mul (cj Gp b Gp.one) x)) els = _
  rw [sum_ext K _ (fun _ => K.mul K.one (Pu K Gp els f ts x)) (fun b => by rw [cj_one, Gp.one_mul, K.one_mul]) els, ← sum_mul]

/-- **A puncture depends only on the conjugacy class.** -/
theorem Pu_conj [DecidableEq G] (hall : ∀ z, OneHotK K els z) (f : G → R) (h t : G) (ts : List G) (x : G) :
    Pu K Gp els f (cj Gp h t :: ts) x = Pu K Gp els f (t :: ts) x := by
  show sum K (fun b => Pu K Gp els f ts (Gp.mul (cj Gp b (cj Gp h t)) x)) els = _
  rw [sum_ext K _ (fun b => Pu K Gp els f ts (Gp.mul (cj Gp (Gp.mul b h) t) x)) (fun b => by rw [cj_cj]) els]
  exact (shr K Gp els hall h (fun b => Pu K Gp els f ts (Gp.mul (cj Gp b t) x))).symm

/-- **Two punctures commute.** -/
theorem Pu_swap [DecidableEq G] (hall : ∀ z, OneHotK K els z) (f : G → R) (s t : G) (ts : List G) (x : G) :
    Pu K Gp els f (s :: t :: ts) x = Pu K Gp els f (t :: s :: ts) x := by
  show sum K (fun a => sum K (fun b => Pu K Gp els f ts (Gp.mul (cj Gp b t) (Gp.mul (cj Gp a s) x))) els) els
    = sum K (fun b => sum K (fun a => Pu K Gp els f ts (Gp.mul (cj Gp a s) (Gp.mul (cj Gp b t) x))) els) els
  rw [sum_swap K (fun b a => Pu K Gp els f ts (Gp.mul (cj Gp a s) (Gp.mul (cj Gp b t) x)))]
  refine sum_ext K _ _ (fun a => ?_) els
  rw [shl K Gp els hall (cj Gp a s) (fun b => Pu K Gp els f ts (Gp.mul (cj Gp b t) (Gp.mul (cj Gp a s) x)))]
  refine sum_ext K _ _ (fun b => congrArg (Pu K Gp els f ts) ?_) els
  rw [← cj_cj Gp (cj Gp a s) b t]
  show Gp.mul (Gp.mul (Gp.mul (cj Gp a s) (cj Gp b t)) (Gp.inv (cj Gp a s))) _ = _
  rw [Gp.assoc, canc Gp, Gp.assoc]

section Surface
variable {J : Type} [DecidableEq J] (lr : List J)
  (χ : J → G → R) (d : J → R)
  (cc : ∀ s, s ∈ lr → ∀ r x, K.mul (d s) (conv K Gp els (χ r) (χ s) x)
      = K.mul (indK K (decide (r = s))) (K.mul (sum K (fun _ => K.one) els) (χ s x)))
  (av : ∀ s, s ∈ lr → ∀ a y, K.mul (d s) (sum K (fun b => χ s (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els)
      = K.mul (sum K (fun _ => K.one) els) (K.mul (χ s a) (χ s y)))
  (sq : ∀ s, s ∈ lr → ∀ y, K.mul (d s) (sum K (fun a => χ s (Gp.mul (Gp.mul a a) y)) els)
      = K.mul (sum K (fun a => χ s (Gp.mul a a)) els) (χ s y))
  (iv : J → R) (hi : ∀ s, s ∈ lr → K.mul (iv s) (d s) = K.one)

/-- Eigenvalue of a list of punctures. -/
def pev (s : J) : List G → R
  | [] => K.one
  | t :: ts => K.mul (pev s ts) (K.mul (K.mul (sum K (fun _ => K.one) els) (iv s)) (χ s t))

include av hi in
omit [DecidableEq J] in
/-- **Characters are eigenfunctions of punctures.** -/
theorem Pu_chr (s : J) (hs : s ∈ lr) : ∀ ts x, Pu K Gp els (χ s) ts x = K.mul (pev K els χ iv s ts) (χ s x)
  | [], x => (K.one_mul _).symm
  | t :: ts, x => by
    show sum K (fun b => Pu K Gp els (χ s) ts _) els = _
    rw [sum_ext K _ _ (fun _ => Pu_chr s hs ts _) els, ← mul_sum]
    have h := congrArg (K.mul (iv s)) (av s hs t x)
    rw [← K.mul_assoc, hi s hs, K.one_mul] at h
    have e : sum K (fun b => χ s (Gp.mul (cj Gp b t) x)) els
        = K.mul (K.mul (K.mul (sum K (fun _ => K.one) els) (iv s)) (χ s t)) (χ s x) := by
      refine h.trans ?_
      rw [← K.mul_assoc, ← K.mul_assoc, K.mul_comm (iv s)]
    rw [e]; exact (K.mul_assoc _ _ _).symm

include av hi in
omit [DecidableEq J] in
theorem Pu_H (c : J → R) (ts : List G) (x : G) : Pu K Gp els (H K lr χ d c) ts x
    = sum K (fun s => K.mul (K.mul (d s) (c s)) (K.mul (pev K els χ iv s ts) (χ s x))) lr := by
  show Pu K Gp els (fun y => sum K (fun s => K.mul (K.mul (d s) (c s)) (χ s y)) lr) ts x = _
  rw [Pu_sum K Gp els (fun s y => K.mul (K.mul (d s) (c s)) (χ s y)) lr ts x]
  exact sum_ext_mem K _ _ lr (fun s hs => by rw [Pu_smul, Pu_chr K Gp els lr χ d av iv hi s hs])

include cc av hi in
/-- **Genus g with punctures.** -/
theorem punct_Z (h1 : ∀ r, χ r Gp.one = d r) (c : J → R) (g : Nat) (ts : List G) :
    Pu K Gp els (S K Gp els (H K lr χ d c) g) ts Gp.one
      = sum K (fun s => K.mul (K.mul (d s) (d s)) (K.mul (K.mul (c s) (ipw K (lam K els iv s) g)) (pev K els χ iv s ts))) lr := by
  rw [Pu_congr K Gp els _ (H K lr χ d (fun s => K.mul (c s) (ipw K (lam K els iv s) g))) (fun x => by
      rw [S_H K Gp els lr χ d cc av iv hi c g x]
      exact sum_ext K _ _ (fun s => by rw [K.mul_assoc, K.mul_assoc, K.mul_assoc]) lr) ts, Pu_H K Gp els lr χ d av iv hi]
  exact sum_ext K _ _ (fun s => by rw [h1, K.mul_comm (pev K els χ iv s ts) (d s), mul4]) lr

include av sq hi in
omit [DecidableEq J] in
/-- **k crosscaps with punctures.** -/
theorem punct_cross (h1 : ∀ r, χ r Gp.one = d r) (c : J → R) (k : Nat) (ts : List G) :
    Pu K Gp els (Cr K Gp els (H K lr χ d c) k) ts Gp.one
      = sum K (fun s => K.mul (K.mul (d s) (d s)) (K.mul (K.mul (c s) (ipw K (kap K Gp els χ iv s) k)) (pev K els χ iv s ts))) lr := by
  rw [Pu_congr K Gp els _ (H K lr χ d (fun s => K.mul (c s) (ipw K (kap K Gp els χ iv s) k))) (fun x => by
      rw [Cr_H K Gp els lr χ d sq iv hi c k x]
      exact sum_ext K _ _ (fun s => by rw [K.mul_assoc, K.mul_assoc, K.mul_assoc]) lr) ts, Pu_H K Gp els lr χ d av iv hi]
  exact sum_ext K _ _ (fun s => by rw [h1, K.mul_comm (pev K els χ iv s ts) (d s), mul4]) lr

include cc av hi in
/-- **Number of solutions with prescribed conjugacy classes.** -/
theorem punct_count [DecidableEq G] (h1 : ∀ r, χ r Gp.one = d r)
    (reg : ∀ x, sum K (fun s => K.mul (d s) (χ s x)) lr = K.mul (sum K (fun _ => K.one) els) (indK K (decide (x = Gp.one))))
    (g : Nat) (ts : List G) :
    K.mul (sum K (fun _ => K.one) els) (Pu K Gp els (S K Gp els (fun x => indK K (decide (x = Gp.one))) g) ts Gp.one)
      = sum K (fun s => K.mul (K.mul (d s) (d s)) (K.mul (ipw K (lam K els iv s) g) (pev K els χ iv s ts))) lr := by
  rw [← Pu_smul, Pu_congr K Gp els _ (S K Gp els (H K lr χ d (fun _ => K.one)) g) (fun x => by
      rw [← S_smul]
      exact S_congr K Gp els _ _ (fun x => by
        rw [← reg x]; exact sum_ext K _ _ (fun s => by
          show _ = K.mul (K.mul (d s) K.one) (χ s x); rw [K.mul_comm (d s) K.one, K.one_mul]) lr) g x) ts,
    punct_Z K Gp els lr χ d cc av iv hi h1]
  exact sum_ext K _ _ (fun s => by rw [K.one_mul]) lr

end Surface

/-- **Spot check in the group of order two: 16 = 2^2 · 2^2, and 0 for an odd number of nontrivial punctures.** -/
theorem punct_check : Pu natS two [true, false] (S natS two [true, false] (fun x => indK natS (decide (x = false))) 1) [true, true] false = 16
    ∧ Pu natS two [true, false] (S natS two [true, false] (fun x => indK natS (decide (x = false))) 1) [true] false = 0 := by decide

end LibGaugePunct

#print axioms LibGaugePunct.Pu_congr
#print axioms LibGaugePunct.Pu_smul
#print axioms LibGaugePunct.Pu_sum
#print axioms LibGaugePunct.cj_one
#print axioms LibGaugePunct.cj_cj
#print axioms LibGaugePunct.Pu_one
#print axioms LibGaugePunct.Pu_conj
#print axioms LibGaugePunct.Pu_swap
#print axioms LibGaugePunct.Pu_chr
#print axioms LibGaugePunct.Pu_H
#print axioms LibGaugePunct.punct_Z
#print axioms LibGaugePunct.punct_cross
#print axioms LibGaugePunct.punct_count
#print axioms LibGaugePunct.punct_check
