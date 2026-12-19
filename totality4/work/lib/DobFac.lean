/-
  lib/DobFac.lean — T46 shared library: exponential decay of correlations for weak interactions of several sites at once
  (lib/DobDecay has pairs).
    E            a list of factors (S, ψ): S a list of sites, ψ a function of the state that depends on the sites in S only,
                 1 ≤ ψ ≤ F and a ψ(t) ≤ (a + e) ψ(t') for all states
    gf E t       the Gibbs weight Π ψ(t);  lw i E t  the product of the factors that contain i
    sh j i       the number of factors that contain both i and j;  mm j i  the same for j ≠ i, and 0 for j = i
    split        gf = (factors without i) * lw i
    fb           the one-site heat-bath weight, normalised to a common total
    fac_bal      gf is in detailed balance with fb
    fb_tv        the influence of j on i is at most e (2 a + e) B! when at most one factor contains both
    fac_decay    if Σ_j mm j i ≤ D, D e (2 a + e) < (a + e)^2 and (a + e)^2 G + D e (2 a + e) q U ≤ (a + e)^2 U then
                 q^R |Z Σ π g f - (Σ π g)(Σ π f)| ≤ Z (Σ π g) U Σ κ
  No constant depends on the number of sites.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobDecay

namespace LibDobFac
open LibSum LibSemi LibKernelMix LibDobProd LibDobrushin LibDobChain LibDobGraph LibDobRatio LibDobGibbs LibDobScan LibKernelProd LibDobEq LibDobPair LibDobCov LibDobDecay

variable {X : Type} (l : List X) (x0 : X)

theorem upd_upd (b c : X) : ∀ (s : List X) (i : Nat), upd (upd s i b) i c = upd s i c
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: s, i + 1 => congrArg (a :: ·) (upd_upd b c s i)

/-! ## Factors -/

/-- Conditions on one factor. -/
def Good (F a e : Nat) (S : List Nat) (ψ : List X → Nat) : Prop :=
  (∀ j t t', Df j t t' → cnt j S = 0 → ψ t = ψ t') ∧ (∀ t, 1 ≤ ψ t) ∧ (∀ t, ψ t ≤ F) ∧ ∀ t t', a * ψ t ≤ (a + e) * ψ t'

def AllG (F a e : Nat) : List (List Nat × (List X → Nat)) → Prop
  | [] => True
  | (S, ψ) :: E => Good F a e S ψ ∧ AllG F a e E

def gf : List (List Nat × (List X → Nat)) → List X → Nat
  | [], _ => 1
  | (_, ψ) :: E, t => ψ t * gf E t

/-- The factors that contain i. -/
def lw (i : Nat) : List (List Nat × (List X → Nat)) → List X → Nat
  | [], _ => 1
  | (S, ψ) :: E, t => match cnt i S with
    | 0 => lw i E t
    | _ + 1 => ψ t * lw i E t

/-- The factors that do not contain i. -/
def rw' (i : Nat) : List (List Nat × (List X → Nat)) → List X → Nat
  | [], _ => 1
  | (S, ψ) :: E, t => match cnt i S with
    | 0 => ψ t * rw' i E t
    | _ + 1 => rw' i E t

/-- The number of factors that contain i. -/
def nf (i : Nat) : List (List Nat × (List X → Nat)) → Nat
  | [] => 0
  | (S, _) :: E => match cnt i S with
    | 0 => nf i E
    | _ + 1 => nf i E + 1

def sh (j i : Nat) : List (List Nat × (List X → Nat)) → Nat
  | [] => 0
  | (S, _) :: E => cnt i S * cnt j S + sh j i E

def mm (E : List (List Nat × (List X → Nat))) (j i : Nat) : Nat := (1 - dl j i) * sh j i E

theorem sh_symm (j i : Nat) : ∀ E : List (List Nat × (List X → Nat)), sh j i E = sh i j E
  | [] => rfl
  | (S, ψ) :: E => by show cnt i S * cnt j S + sh j i E = cnt j S * cnt i S + sh i j E; rw [sh_symm j i E, Nat.mul_comm]

theorem mm_symm (E : List (List Nat × (List X → Nat))) (j i : Nat) : mm E j i = mm E i j := by
  show (1 - dl j i) * sh j i E = (1 - dl i j) * sh i j E
  rw [sh_symm, dl_comm]

theorem split (i : Nat) (t : List X) : ∀ E, gf E t = rw' i E t * lw i E t
  | [] => rfl
  | (S, ψ) :: E => by
    show ψ t * gf E t = _
    rw [split i t E]
    cases h : cnt i S with
    | zero => simp only [rw', lw, h]; generalize ψ t = x; generalize rw' i E t = y; generalize lw i E t = z; lib_nat
    | succ k => simp only [rw', lw, h]; generalize ψ t = x; generalize rw' i E t = y; generalize lw i E t = z; lib_nat

variable (F a e : Nat)

theorem rest_same (i : Nat) {t t' : List X} (h : Df i t t') : ∀ E, AllG F a e E → rw' i E t = rw' i E t'
  | [], _ => rfl
  | (S, ψ) :: E, g => by
    have ih := rest_same i h E g.2
    cases q : cnt i S with
    | zero => simp only [rw', q]; rw [ih, g.1.1 i t t' h q]
    | succ k => simp only [rw', q]; exact ih

theorem zero_add_zero {x y : Nat} (h : x + y = 0) : x = 0 ∧ y = 0 :=
  ⟨Nat.le_antisymm (Nat.le_trans (Nat.le_add_right x y) (Nat.le_of_eq h)) (Nat.zero_le _),
    Nat.le_antisymm (Nat.le_trans (Nat.le_add_left y x) (Nat.le_of_eq h)) (Nat.zero_le _)⟩

theorem lw_same (j i : Nat) {t t' : List X} (h : Df j t t') : ∀ E, AllG F a e E → sh j i E = 0 → lw i E t = lw i E t'
  | [], _, _ => rfl
  | (S, ψ) :: E, g, z => by
    have z' := zero_add_zero (show cnt i S * cnt j S + sh j i E = 0 from z)
    have ih := lw_same j i h E g.2 z'.2
    cases q : cnt i S with
    | zero => simp only [lw, q]; exact ih
    | succ k =>
      have c : cnt j S = 0 := by
        have w := z'.1; rw [q] at w
        refine Nat.le_antisymm (Nat.le_trans ?_ (Nat.le_of_eq w)) (Nat.zero_le _)
        exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_refl _))
      simp only [lw, q]; rw [ih, g.1.1 j t t' h c]

/-- **At most one common factor changes.** -/
theorem lw_ratio (j i : Nat) {t t' : List X} (h : Df j t t') : ∀ E, AllG F a e E → sh j i E ≤ 1 → a * lw i E t ≤ (a + e) * lw i E t'
  | [], _, _ => Nat.mul_le_mul (Nat.le_add_right a e) (Nat.le_refl 1)
  | (S, ψ) :: E, g, z => by
    have z0 : cnt i S * cnt j S + sh j i E ≤ 1 := z
    cases q : cnt i S with
    | zero => simp only [lw, q]; exact lw_ratio j i h E g.2 (Nat.le_trans (Nat.le_add_left _ _) z0)
    | succ k =>
      simp only [lw, q]
      rw [q] at z0
      cases c : cnt j S with
      | zero =>
        rw [g.1.1 j t t' h c]
        have ih := Nat.mul_le_mul (Nat.le_refl (ψ t')) (lw_ratio j i h E g.2 (Nat.le_trans (Nat.le_add_left _ _) z0))
        refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans ih (Nat.le_of_eq ?_))
        · generalize ψ t' = x; generalize lw i E t = y; lib_nat
        · generalize ψ t' = x; generalize lw i E t' = y; lib_nat
      | succ m =>
        rw [c] at z0
        have one : 1 ≤ (k + 1) * (m + 1) := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ (Nat.zero_le m))
        have r0 : sh j i E = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (Nat.add_comm (sh j i E) 1))
          (Nat.le_trans (Nat.add_le_add one (Nat.le_refl _)) z0))) (Nat.zero_le _)
        rw [lw_same F a e j i h E g.2 r0]
        have r := Nat.mul_le_mul (g.1.2.2.2 t t') (Nat.le_refl (lw i E t'))
        refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans r (Nat.le_of_eq ?_))
        · generalize ψ t = x; generalize lw i E t' = y; lib_nat
        · generalize ψ t' = x; generalize lw i E t' = y; lib_nat

theorem lw_pos (i : Nat) (t : List X) : ∀ E, AllG F a e E → 1 ≤ lw i E t
  | [], _ => Nat.le_refl 1
  | (S, ψ) :: E, g => by
    have ih := lw_pos i t E g.2
    cases q : cnt i S with
    | zero => simp only [lw, q]; exact ih
    | succ k => simp only [lw, q]; exact Nat.mul_le_mul (g.1.2.1 t) ih

theorem lw_le (i : Nat) (t : List X) : ∀ E, AllG F a e E → lw i E t ≤ F ^ nf i E
  | [], _ => Nat.le_refl 1
  | (S, ψ) :: E, g => by
    have ih := lw_le i t E g.2
    cases q : cnt i S with
    | zero => simp only [lw, nf, q]; exact ih
    | succ k => simp only [lw, nf, q]; exact Nat.le_trans (Nat.mul_le_mul (g.1.2.2.1 t) ih) (Nat.le_of_eq (Nat.mul_comm _ _))

/-! ## The heat-bath weights -/

variable (M : Nat) (E : List (List Nat × (List X → Nat)))

def fb (s : List X) (i : Nat) (b : X) : Nat := (a + e) * (a + e) * nrm l (l.length * F ^ M) (fun b => lw i E (upd s i b)) b

section Main
variable (hE : AllG F a e E) (hl : 0 < l.length) (hF : 1 ≤ F) (hM : ∀ i, nf i E ≤ M)

include hE hl in
theorem fs_pos (s : List X) (i : Nat) : 0 < sum natS (fun b => lw i E (upd s i b)) l :=
  Nat.le_trans hl (Nat.le_trans (Nat.le_of_eq ((len_sum 1 l).trans (Nat.mul_one _)).symm) (sum_le _ _ (fun b => lw_pos F a e i (upd s i b) E hE) l))

include hE hF hM in
theorem fs_le (s : List X) (i : Nat) : sum natS (fun b => lw i E (upd s i b)) l ≤ l.length * F ^ M :=
  Nat.le_trans (sum_le _ (fun _ => F ^ M) (fun b => Nat.le_trans (lw_le F a e i (upd s i b) E hE) (pow_le F hF _ _ (hM i))) l) (Nat.le_of_eq (len_sum _ l))

include hE hl hF hM in
theorem fb_total (s : List X) (i : Nat) : sum natS (fb l F a e M E s i) l = WW l F a e M :=
  (mul_sum natS ((a + e) * (a + e)) _ l).symm.trans (congrArg (((a + e) * (a + e)) * ·)
    (nrm_total l _ _ (fs_pos l F a e E hE hl s i) (fs_le l F a e M E hE hF hM s i)))

include x0 hE in
/-- States that agree or differ at i have the same rest. -/
theorem rest_upd (s : List X) (i : Nat) (b : X) : rw' i E (upd s i b) = rw' i E s := by
  have q := upd_two b (nthD x0 s i) s i
  rw [upd_self] at q
  cases q with
  | inl q => rw [q]
  | inr q => exact rest_same F a e i q E hE

include hE in
/-- **Detailed balance.** -/
theorem fac_bal (L : Nat) : Bal x0 (fb l F a e M E) L (gf E) := by
  intro i _ s _ b
  show gf E s * ((a + e) * (a + e) * (lw i E (upd s i b) * cof (l.length * F ^ M) (sum natS (fun b => lw i E (upd s i b)) l)))
    = gf E (upd s i b) * ((a + e) * (a + e) * (lw i E (upd (upd s i b) i (nthD x0 s i))
        * cof (l.length * F ^ M) (sum natS (fun c => lw i E (upd (upd s i b) i c)) l)))
  rw [sum_ext natS (fun c => lw i E (upd (upd s i b) i c)) (fun c => lw i E (upd s i c)) (fun c => by rw [upd_upd]) l, upd_upd, upd_self,
    split i s E, split i (upd s i b) E, rest_upd x0 F a e E hE s i b]
  generalize cof (l.length * F ^ M) (sum natS (fun b => lw i E (upd s i b)) l) = x; generalize rw' i E s = y
  generalize lw i E s = z; generalize lw i E (upd s i b) = t; lib_nat

variable (ha : 0 < a) (hn : ∀ j i, mm E j i ≤ 1)

include hE hl hF hM ha hn in
/-- **The influence of one site.** -/
theorem fb_tv (j : Nat) (s s' : List X) (h : Df j s s') (i : Nat) :
    TV l (fb l F a e M E s i) (fb l F a e M E s' i) (e * (2 * a + e) * BB l F M * mm E j i) := by
  have eqv : (∀ b, lw i E (upd s i b) = lw i E (upd s' i b)) → TV l (fb l F a e M E s i) (fb l F a e M E s' i) (e * (2 * a + e) * BB l F M * mm E j i) := fun v => by
    have w : ∀ b, fb l F a e M E s' i b = fb l F a e M E s i b := fun b => by
      show (a + e) * (a + e) * (lw i E (upd s' i b) * cof (l.length * F ^ M) (sum natS (fun b => lw i E (upd s' i b)) l))
        = (a + e) * (a + e) * (lw i E (upd s i b) * cof (l.length * F ^ M) (sum natS (fun b => lw i E (upd s i b)) l))
      rw [← v b, ← sum_ext natS _ _ v l]
    exact ⟨_, fun _ => 0, fun _ => 0, 0, fun _ => rfl, fun b => w b, zsum l, zsum l, Nat.zero_le _⟩
  cases dl_or j i with
  | inr q => exact eqv (fun b => by
      cases upd_df h b i with
      | inl r => rw [r.2]
      | inr r => exact absurd (r.1.symm.trans q) (fun z => nomatch z))
  | inl q =>
    have hd : ∀ b, Df j (upd s i b) (upd s' i b) := fun b => by
      cases upd_df h b i with
      | inl r => exact absurd (q.symm.trans r.1) (fun z => nomatch z)
      | inr r => exact r.2
    have m1 : mm E j i = sh j i E := by show (1 - dl j i) * sh j i E = sh j i E; rw [q]; exact Nat.one_mul _
    have n1 := hn j i
    rw [m1] at n1
    match hc : sh j i E, n1 with
    | 0, _ => exact eqv (fun b => lw_same F a e j i (hd b) E hE hc)
    | 1, _ =>
      have n1 : sh j i E ≤ 1 := Nat.le_of_eq hc
      rw [m1, hc, Nat.mul_one]
      exact nrm_tv l (l.length * F ^ M) a e ha _ _ (fs_pos l F a e E hE hl s i) (fs_le l F a e M E hE hF hM s i)
        (fs_pos l F a e E hE hl s' i) (fs_le l F a e M E hE hF hM s' i)
        (fun b => lw_ratio F a e j i (hd b) E hE n1) (fun b => lw_ratio F a e j i (Df_symm (hd b)) E hE n1)
    | k + 2, p => exact absurd (Nat.le_of_succ_le_succ p) (Nat.not_succ_le_zero k)

variable (D N : Nat) (hD : ∀ i, sg (fun j => mm E j i) (N + 1) ≤ D) (hN : 0 < N)
  (f g : List X → Nat) (d κ r : Nat → Nat) (R q U G : Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + d j) (hq : 1 ≤ q)
  (hr : ∀ j i, mm E j i = 0 ∨ r i ≤ r j + 1) (hd : ∀ j, d j = 0 ∨ (d j ≤ G ∧ r j = R))
  (hg : ∀ i, κ i = 0 → ∀ s b, g (upd s i b) = g s) (hκ : ∀ i, κ i = 0 ∨ r i = 0)
  (hw : D * (e * (2 * a + e)) < (a + e) * (a + e)) (hU : (a + e) * (a + e) * G + D * (e * (2 * a + e)) * q * U ≤ (a + e) * (a + e) * U)

/-- The Dobrushin constant. -/
def AF : Nat := D * (e * (2 * a + e) * BB l F M)

include hD in
theorem col (i : Nat) : sg (fun j => e * (2 * a + e) * BB l F M * mm E j i) (N + 1) ≤ AF l F a e M D := by
  rw [sg_mul]; exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) (hD i)) (Nat.le_of_eq (Nat.mul_comm _ _))

include hw in
theorem AF_lt : AF l F a e M D < WW l F a e M := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul hw (Nat.le_refl (BB l F M)))
  refine Nat.le_trans (Nat.add_le_add (Nat.le_refl (AF l F a e M D)) (show 1 ≤ BB l F M from fac_pos _)) (Nat.le_of_eq ?_)
  show D * (e * (2 * a + e) * BB l F M) + BB l F M = (D * (e * (2 * a + e)) + 1) * BB l F M
  generalize BB l F M = x; lib_nat

include hU in
theorem AF_cond : WW l F a e M * G + AF l F a e M D * q * U ≤ WW l F a e M * U := by
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul hU (Nat.le_refl (BB l F M))) (Nat.le_of_eq ?_))
  · show (a + e) * (a + e) * BB l F M * G + D * (e * (2 * a + e) * BB l F M) * q * U = _
    generalize BB l F M = x; lib_nat
  · show _ = (a + e) * (a + e) * BB l F M * U
    generalize BB l F M = x; lib_nat

include x0 hE hl hF hM ha hn hD hN hf hq hr hd hg hκ hw hU in
/-- **Exponential decay of correlations for weak interactions of several sites.** -/
theorem fac_decay :
    q ^ R * (sum natS (gf E) (cfg l (N + 1)) * sum natS (fun s => gf E s * g s * f s) (cfg l (N + 1)))
      ≤ q ^ R * (sum natS (fun s => gf E s * g s) (cfg l (N + 1)) * sum natS (fun s => gf E s * f s) (cfg l (N + 1)))
        + sum natS (gf E) (cfg l (N + 1)) * (sum natS (fun s => gf E s * g s) (cfg l (N + 1)) * (U * sg κ (N + 1))) ∧
    q ^ R * (sum natS (fun s => gf E s * g s) (cfg l (N + 1)) * sum natS (fun s => gf E s * f s) (cfg l (N + 1)))
      ≤ q ^ R * (sum natS (gf E) (cfg l (N + 1)) * sum natS (fun s => gf E s * g s * f s) (cfg l (N + 1)))
        + sum natS (gf E) (cfg l (N + 1)) * (sum natS (fun s => gf E s * g s) (cfg l (N + 1)) * (U * sg κ (N + 1))) := by
  have lt := AF_lt l F a e M D hw
  have pos : 0 < N * WW l F a e M + AF l F a e M D :=
    Nat.le_trans (Nat.mul_le_mul hN (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) lt)) (Nat.le_add_right _ _)
  have hr' : ∀ j i, i < N + 1 → e * (2 * a + e) * BB l F M * mm E j i = 0 ∨ r i ≤ r j + 1 := fun j i _ => by
    cases hr j i with
    | inl z => rw [z]; exact Or.inl rfl
    | inr z => exact Or.inr z
  have row : ∀ j, j < N + 1 → sg (fun i => e * (2 * a + e) * BB l F M * mm E j i) (N + 1) ≤ AF l F a e M D := fun j _ =>
    Nat.le_trans (Nat.le_of_eq (sg_ext _ _ (fun i => by rw [mm_symm E j i]) (N + 1))) (col l F a e M E D N hD j)
  exact ⟨decay_up (WW l F a e M) (fun j i => e * (2 * a + e) * BB l F M * mm E j i) N r R q U G (AF l F a e M D) d hq hr' hd
      row (AF_cond l F a e M D q U G hU) l x0 (fb l F a e M E) (fb_total l F a e M E hE hl hF hM) κ
      (fb_tv l F a e M E hE hl hF hM ha hn) f hf (AF l F a e M D) (col l F a e M E D N hD) lt pos
      (gf E) g (fac_bal l x0 F a e M E hE (N + 1)) hg hκ,
    decay_lo (WW l F a e M) (fun j i => e * (2 * a + e) * BB l F M * mm E j i) N r R q U G (AF l F a e M D) d hq hr' hd
      row (AF_cond l F a e M D q U G hU) l x0 (fb l F a e M E) (fb_total l F a e M E hE hl hF hM) κ
      (fb_tv l F a e M E hE hl hF hM ha hn) f hf (AF l F a e M D) (col l F a e M E D N hD) lt pos
      (gf E) g (fac_bal l x0 F a e M E hE (N + 1)) hg hκ⟩

end Main

end LibDobFac

#print axioms LibDobFac.upd_upd
#print axioms LibDobFac.sh_symm
#print axioms LibDobFac.mm_symm
#print axioms LibDobFac.split
#print axioms LibDobFac.rest_same
#print axioms LibDobFac.zero_add_zero
#print axioms LibDobFac.lw_same
#print axioms LibDobFac.lw_ratio
#print axioms LibDobFac.lw_pos
#print axioms LibDobFac.lw_le
#print axioms LibDobFac.fs_pos
#print axioms LibDobFac.fs_le
#print axioms LibDobFac.fb_total
#print axioms LibDobFac.rest_upd
#print axioms LibDobFac.fac_bal
#print axioms LibDobFac.fb_tv
#print axioms LibDobFac.col
#print axioms LibDobFac.AF_lt
#print axioms LibDobFac.AF_cond
#print axioms LibDobFac.fac_decay
