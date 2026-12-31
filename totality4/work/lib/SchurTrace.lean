/-
  lib/SchurTrace.lean — T46 shared library (G854–G855): trace of the average and Schur orthogonality for the same representation.

  adding ρ(1) = I to the LibSchur setting (finite group G, multiplicative ρ : G → matrices):
    chr_cyc               tr(XY) = tr(YX)
    chr_avg               tr(Σ_g ρ(g) A ρ(g⁻¹)) = Σ_g tr A  (= |G|·tr A)
    avg_E                 (Σ_g ρ(g) E_jk ρ(g⁻¹))_il = Σ_g ρ(g)_ij ρ(g⁻¹)_kl
    schur_same            if all intertwiners are scalars λ·I then d·Σ_g ρ(g)_ij ρ(g⁻¹)_kl = |G|·δ_jk δ_il  (d = |l|)
  any commutative semiring. (If d is invertible, multiply by 1/d to get the usual form.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Schur

namespace LibSchurTrace
open LibSum LibSemi LibGS LibLegSum LibSchur

variable {R : Type} (K : CSemi R) {ι : Type}

theorem chr_cyc (l : List ι) (X Y : ι → ι → R) : chr K l (mm K l X Y) = chr K l (mm K l Y X) := by
  show sum K (fun i => sum K (fun k => K.mul (X i k) (Y k i)) l) l
    = sum K (fun k => sum K (fun i => K.mul (Y k i) (X i k)) l) l
  rw [sum_swap]
  exact sum_ext K _ _ (fun k => sum_ext K _ _ (fun i => K.mul_comm _ _) l) l

theorem chr_congr (l : List ι) (X Y : ι → ι → R) (h : ∀ a b, X a b = Y a b) : chr K l X = chr K l Y :=
  sum_ext K _ _ (fun a => h a a) l

theorem pick_comm [DecidableEq ι] (l : List ι) (a : ι) (ha : OneHotK K l a) (f : ι → R) :
    sum K (fun b => K.mul (f b) (indK K (decide (b = a)))) l = f a := by
  rw [sum_ext K _ _ (fun b => K.mul_comm _ _) l]
  exact pickK K l a ha f

/-- tr(A·I) = tr A. -/
theorem chr_mm_id [DecidableEq ι] (l : List ι) (hl : ∀ a, a ∈ l → OneHotK K l a) (A : ι → ι → R) :
    chr K l (mm K l A (fun a b => indK K (decide (a = b)))) = chr K l A := by
  refine sum_ext_mem K _ _ l (fun a ha => ?_)
  show sum K (fun b => K.mul (A a b) (indK K (decide (b = a)))) l = A a a
  exact pick_comm K l a (hl a ha) (A a)

section Group
variable {G : Type} (Gp : Grp G) [DecidableEq G] (els : List G) (hall : ∀ z, OneHotK K els z) (l : List ι)
  [DecidableEq ι] (hl : ∀ a, a ∈ l → OneHotK K l a)
  (ρ : G → ι → ι → R)
  (hρ : ∀ g h i j, ρ (Gp.mul g h) i j = mm K l (ρ g) (ρ h) i j)
  (h1 : ∀ a b, ρ Gp.one a b = indK K (decide (a = b)))

omit [DecidableEq G] in
include hl hρ h1 in
/-- **Trace preservation.** tr(ρ(g) A ρ(g⁻¹)) = tr A. -/
theorem chr_conj (g : G) (A : ι → ι → R) : chr K l (mm K l (ρ g) (mm K l A (ρ (Gp.inv g)))) = chr K l A := by
  rw [chr_cyc]
  have e : ∀ a b, mm K l (mm K l A (ρ (Gp.inv g))) (ρ g) a b = mm K l A (fun a b => indK K (decide (a = b))) a b := by
    intro a b
    rw [mm_assoc]
    refine mm_congr K l _ _ _ _ (fun _ _ => rfl) (fun c d => ?_) a b
    rw [← hρ, Gp.inv_mul, h1]
  rw [chr_congr K l _ _ e]
  exact chr_mm_id K l hl A

omit [DecidableEq G] in
include hl hρ h1 in
/-- **Trace of the average.** tr(Σ_g ρ(g) A ρ(g⁻¹)) = Σ_g tr A. -/
theorem chr_avg (A : ι → ι → R) :
    chr K l (avg K Gp els l l ρ ρ A) = sum K (fun _ => chr K l A) els := by
  show sum K (fun a => sum K (fun g => mm K l (ρ g) (mm K l A (ρ (Gp.inv g))) a a) els) l = _
  rw [sum_swap]
  exact sum_ext K _ _ (fun g => chr_conj K Gp l hl ρ hρ h1 g A) els

omit [DecidableEq G] in
/-- Entries of the averaged matrix unit. -/
theorem avg_E (lb : List ι) (σ : G → ι → ι → R) (j k : ι) (hj : OneHotK K l j) (hk : OneHotK K lb k) (i m : ι) :
    avg K Gp els l lb ρ σ (E K j k) i m = sum K (fun g => K.mul (ρ g i j) (σ (Gp.inv g) k m)) els := by
  unfold avg
  refine sum_ext K _ _ (fun g => ?_) els
  show sum K (fun a => K.mul (ρ g i a) (mm K lb (E K j k) (σ (Gp.inv g)) a m)) l = _
  rw [sum_ext K _ _ (fun a => by rw [mm_E_right K lb j k hk]) l]
  exact mm_ind_left K l j hj (ρ g) (fun _ => σ (Gp.inv g) k m) i

theorem chr_E (j k : ι) (hj : OneHotK K l j) : chr K l (E K j k) = indK K (decide (j = k)) :=
  pickK K l j hj (fun a => indK K (decide (a = k)))

omit [DecidableEq G] in
theorem sum_const_mul (c : R) : ∀ es : List G, sum K (fun _ => c) es = K.mul (sum K (fun _ => K.one) es) c := by
  intro es
  rw [sum_mul]
  exact sum_ext K _ _ (fun _ => (K.one_mul c).symm) es

include hall hl hρ h1 in
/-- **Schur orthogonality for the same representation.** If all intertwiners are scalars then d·Σ_g ρ(g)_ij ρ(g⁻¹)_km = |G|·δ_jk·δ_im. -/
theorem schur_same
    (scal : ∀ T : ι → ι → R, (∀ h i m, mm K l (ρ h) T i m = mm K l T (ρ h) i m) →
      ∃ c : R, ∀ i m, T i m = K.mul c (indK K (decide (i = m))))
    (i j k m : ι) (hj : OneHotK K l j) (hk : OneHotK K l k) :
    K.mul (sum K (fun _ => K.one) l) (sum K (fun g => K.mul (ρ g i j) (ρ (Gp.inv g) k m)) els)
      = K.mul (sum K (fun _ => K.one) els) (K.mul (indK K (decide (j = k))) (indK K (decide (i = m)))) := by
  have hρ' := hρ
  obtain ⟨c, hc⟩ := scal (avg K Gp els l l ρ ρ (E K j k))
    (fun h a b => avg_intertwine K Gp els hall l l ρ ρ hρ hρ' (E K j k) h a b)
  -- trace: d·c = |G|·δ_jk
  have htr : K.mul (sum K (fun _ => K.one) l) c = K.mul (sum K (fun _ => K.one) els) (indK K (decide (j = k))) := by
    have e1 := chr_avg K Gp els l hl ρ hρ h1 (E K j k)
    rw [chr_E K l j k hj, sum_const_mul K _ els] at e1
    rw [← e1]
    have e2 : chr K l (avg K Gp els l l ρ ρ (E K j k)) = sum K (fun a => K.mul c (indK K (decide (a = a)))) l :=
      sum_ext K _ _ (fun a => hc a a) l
    rw [e2, K.mul_comm, mul_sum]
    exact sum_ext K _ _ (fun a => by rw [decide_eq_true (rfl : a = a)]; rfl) l
  rw [← avg_E K Gp els l ρ l ρ j k hj hk i m, hc i m, ← K.mul_assoc, htr, K.mul_assoc]

end Group

end LibSchurTrace

#print axioms LibSchurTrace.chr_cyc
#print axioms LibSchurTrace.chr_mm_id
#print axioms LibSchurTrace.chr_conj
#print axioms LibSchurTrace.chr_avg
#print axioms LibSchurTrace.avg_E
#print axioms LibSchurTrace.chr_E
#print axioms LibSchurTrace.schur_same

#print axioms LibSchurTrace.chr_congr
#print axioms LibSchurTrace.pick_comm
#print axioms LibSchurTrace.sum_const_mul
