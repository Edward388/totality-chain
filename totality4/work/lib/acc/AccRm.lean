/-
  lib/acc/AccRm.lean — T46 shared library, P vs NP cell 5' (round 610, Yu ladder Y7c). Setting variables to zero in the
  square-zero algebra R[x]/(x_i^2): Rm Z sets x_j = 0 for every j in Z. It is a ring map (Rm_add, Rm_mul, Rm_one),
  sends lin u to lin of u with the coordinates in Z cleared (Rm_lin) and PS U to PS of the cleared forms (Rm_PS),
  composes by union (Rm_comp) and keeps degree bounds (Rm_deg). Over a field: if f is nonzero of degree at most d and
  clearing any single variable of T kills f, then T has at most d elements (count). The greedy clearing grd keeps a
  nonzero g nonzero while clearing every variable it can; then at most d variables are left (grd_small).
    Rm, Rm_zero, Rm_add, Rm_mul, Rm_one, Rm_cst, msk, Rm_lin, Rm_PS, Rm_comp, Rm_congr, Rm_none, Rm_deg, single,
    cntT, beq_lt, count, grd, grd_step, grd_mono, grd_mono', grd_nz, grd_kill, or_abs, isZ_eq, grd_small
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGatesOff
namespace LibAccRm
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR cst)
open LibAccALMTop (lin)
open LibAccTopDeg (degLe degLe_zero zero_eq)
open LibAccCube1 (isZ isZ_zero)
open LibAccALMSol (isZ_zero_self)
open LibAccThm5Lin (Fld)
open LibAccQG (PS)
open LibAccQExt (pair_eq)

variable {R : Type} (K : CRing R)

/-- Set x_j = 0 for every j in Z. -/
def Rm (Z : Nat → Bool) : (n : Nat) → Sq R n → Sq R n
  | 0, f => f
  | n + 1, f => (Rm Z n f.1, cond (Z n) (sqR K n).zero (Rm Z n f.2))

theorem Rm_zero (Z : Nat → Bool) : ∀ n, Rm K Z n (sqR K n).zero = (sqR K n).zero
  | 0 => rfl
  | n + 1 => by
    show (Rm K Z n (sqR K n).zero, cond (Z n) (sqR K n).zero (Rm K Z n (sqR K n).zero)) = ((sqR K n).zero, (sqR K n).zero)
    rw [Rm_zero Z n]; cases Z n <;> rfl

theorem Rm_add (Z : Nat → Bool) : ∀ n (f g : Sq R n), Rm K Z n ((sqR K n).add f g) = (sqR K n).add (Rm K Z n f) (Rm K Z n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show (Rm K Z n ((sqR K n).add f.1 g.1), cond (Z n) (sqR K n).zero (Rm K Z n ((sqR K n).add f.2 g.2)))
      = ((sqR K n).add (Rm K Z n f.1) (Rm K Z n g.1),
         (sqR K n).add (cond (Z n) (sqR K n).zero (Rm K Z n f.2)) (cond (Z n) (sqR K n).zero (Rm K Z n g.2)))
    rw [Rm_add Z n f.1 g.1, Rm_add Z n f.2 g.2]
    cases Z n with
    | false => rfl
    | true =>
      let A := sqR K n
      exact pair_eq rfl (show A.zero = A.add A.zero A.zero by lib_ring)

theorem Rm_mul (Z : Nat → Bool) : ∀ n (f g : Sq R n), Rm K Z n ((sqR K n).mul f g) = (sqR K n).mul (Rm K Z n f) (Rm K Z n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show (Rm K Z n ((sqR K n).mul f.1 g.1),
        cond (Z n) (sqR K n).zero (Rm K Z n ((sqR K n).add ((sqR K n).mul f.1 g.2) ((sqR K n).mul f.2 g.1))))
      = ((sqR K n).mul (Rm K Z n f.1) (Rm K Z n g.1),
         (sqR K n).add ((sqR K n).mul (Rm K Z n f.1) (cond (Z n) (sqR K n).zero (Rm K Z n g.2)))
           ((sqR K n).mul (cond (Z n) (sqR K n).zero (Rm K Z n f.2)) (Rm K Z n g.1)))
    rw [Rm_mul Z n f.1 g.1, Rm_add K Z n, Rm_mul Z n f.1 g.2, Rm_mul Z n f.2 g.1]
    cases Z n with
    | false => rfl
    | true =>
      let A := sqR K n
      exact pair_eq rfl (show A.zero = A.add (A.mul (Rm K Z n f.1) A.zero) (A.mul A.zero (Rm K Z n g.1)) by lib_ring)

theorem Rm_one (Z : Nat → Bool) : ∀ n, Rm K Z n (sqR K n).one = (sqR K n).one
  | 0 => rfl
  | n + 1 => by
    show (Rm K Z n (sqR K n).one, cond (Z n) (sqR K n).zero (Rm K Z n (sqR K n).zero)) = ((sqR K n).one, (sqR K n).zero)
    rw [Rm_one Z n, Rm_zero K Z n]; cases Z n <;> rfl

theorem Rm_cst (Z : Nat → Bool) (c : R) : ∀ n, Rm K Z n (cst K c n) = cst K c n
  | 0 => rfl
  | n + 1 => by
    show (Rm K Z n (cst K c n), cond (Z n) (sqR K n).zero (Rm K Z n (sqR K n).zero)) = (cst K c n, (sqR K n).zero)
    rw [Rm_cst Z c n, Rm_zero K Z n]; cases Z n <;> rfl

/-- A form with the coordinates in Z cleared. -/
def msk (Z : Nat → Bool) (u : Nat → R) : Nat → R := fun j => cond (Z j) K.zero (u j)

theorem Rm_lin (Z : Nat → Bool) (u : Nat → R) : ∀ n, Rm K Z n (lin K u n) = lin K (msk K Z u) n
  | 0 => rfl
  | n + 1 => by
    show (Rm K Z n (lin K u n), cond (Z n) (sqR K n).zero (Rm K Z n (cst K (u n) n)))
      = (lin K (msk K Z u) n, cst K (cond (Z n) K.zero (u n)) n)
    rw [Rm_lin Z u n, Rm_cst K Z (u n) n]
    cases Z n with
    | false => rfl
    | true => exact pair_eq rfl (LibAccThm5Lin.cst_zero K n).symm

theorem Rm_PS (Z : Nat → Bool) (N : Nat) : ∀ U : List (Nat → R), Rm K Z N (PS K N U) = PS K N (U.map (msk K Z))
  | [] => Rm_one K Z N
  | u :: U => by
    show Rm K Z N ((sqR K N).mul ((sqR K N).mul (lin K u N) (lin K u N)) (PS K N U))
      = (sqR K N).mul ((sqR K N).mul (lin K (msk K Z u) N) (lin K (msk K Z u) N)) (PS K N (U.map (msk K Z)))
    rw [Rm_mul, Rm_mul, Rm_lin, Rm_PS Z N U]

theorem Rm_comp (A B : Nat → Bool) : ∀ n (f : Sq R n), Rm K A n (Rm K B n f) = Rm K (fun j => A j || B j) n f
  | 0, _ => rfl
  | n + 1, f => by
    show (Rm K A n (Rm K B n f.1), cond (A n) (sqR K n).zero (Rm K A n (cond (B n) (sqR K n).zero (Rm K B n f.2))))
      = (Rm K (fun j => A j || B j) n f.1, cond (A n || B n) (sqR K n).zero (Rm K (fun j => A j || B j) n f.2))
    rw [Rm_comp A B n f.1]
    cases A n with
    | true => rfl
    | false =>
      cases B n with
      | false => exact pair_eq rfl (Rm_comp A B n f.2)
      | true => exact pair_eq rfl (Rm_zero K A n)

theorem Rm_congr (A B : Nat → Bool) : ∀ n, (∀ j, j < n → A j = B j) → ∀ f : Sq R n, Rm K A n f = Rm K B n f
  | 0, _, _ => rfl
  | n + 1, h, f => by
    show (Rm K A n f.1, cond (A n) (sqR K n).zero (Rm K A n f.2)) = (Rm K B n f.1, cond (B n) (sqR K n).zero (Rm K B n f.2))
    have h' : ∀ j, j < n → A j = B j := fun j hj => h j (Nat.lt_succ_of_lt hj)
    rw [Rm_congr A B n h' f.1, Rm_congr A B n h' f.2, h n (Nat.lt_succ_self n)]

theorem Rm_none (Z : Nat → Bool) : ∀ n, (∀ j, j < n → Z j = false) → ∀ f : Sq R n, Rm K Z n f = f
  | 0, _, _ => rfl
  | n + 1, h, f => by
    show (Rm K Z n f.1, cond (Z n) (sqR K n).zero (Rm K Z n f.2)) = f
    have h' : ∀ j, j < n → Z j = false := fun j hj => h j (Nat.lt_succ_of_lt hj)
    rw [Rm_none Z n h' f.1, Rm_none Z n h' f.2, h n (Nat.lt_succ_self n)]
    rfl

theorem Rm_deg (Z : Nat → Bool) : ∀ n (f : Sq R n) d, degLe K n f d → degLe K n (Rm K Z n f) d
  | 0, _, _, _ => trivial
  | n + 1, f, 0, h => by
    refine ⟨Rm_deg Z n f.1 0 h.1, ?_⟩
    show cond (Z n) (sqR K n).zero (Rm K Z n f.2) = (sqR K n).zero
    have e : f.2 = (sqR K n).zero := h.2
    rw [e, Rm_zero K Z n]; cases Z n <;> rfl
  | n + 1, f, d + 1, h => by
    refine ⟨Rm_deg Z n f.1 (d + 1) h.1, ?_⟩
    show degLe K n (cond (Z n) (sqR K n).zero (Rm K Z n f.2)) d
    cases Z n with
    | true => exact degLe_zero K n d
    | false => exact Rm_deg Z n f.2 d h.2

def single (i : Nat) : Nat → Bool := fun j => Nat.beq j i

def cntT (T : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cntT T n + cond (T n) 1 0

theorem beq_lt (j n : Nat) (h : j < n) : Nat.beq j n = false := by
  cases e : Nat.beq j n with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e ▸ h) (Nat.lt_irrefl n)

/-- **Counting variables that each kill f.** -/
theorem count (F : Fld K) (T : Nat → Bool) : ∀ n (f : Sq R n) d, degLe K n f d → isZ K F.dz n f = false →
    (∀ i, i < n → T i = true → Rm K (single i) n f = (sqR K n).zero) → cntT T n ≤ d
  | 0, _, d, _, _, _ => Nat.zero_le d
  | n + 1, f, d, hd, hz, hR => by
    have hR' : ∀ i, i < n → T i = true → Rm K (single i) n f.1 = (sqR K n).zero ∧ Rm K (single i) n f.2 = (sqR K n).zero := by
      intro i hi hT
      have q : (Rm K (single i) n f.1, cond (Nat.beq n i) (sqR K n).zero (Rm K (single i) n f.2)) = ((sqR K n).zero, (sqR K n).zero) :=
        hR i (Nat.lt_succ_of_lt hi) hT
      have hne : Nat.beq n i = false := by
        cases e : Nat.beq n i with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true e ▸ hi) (Nat.lt_irrefl i)
      rw [hne] at q
      exact ⟨congrArg Prod.fst q, congrArg Prod.snd q⟩
    have hz' : (isZ K F.dz n f.1 && isZ K F.dz n f.2) = false := hz
    have z0 := isZ_zero_self K F.dz F.dz_zero n
    show cntT T n + cond (T n) 1 0 ≤ d
    cases hT : T n with
    | true =>
      have q : (Rm K (single n) n f.1, cond (Nat.beq n n) (sqR K n).zero (Rm K (single n) n f.2)) = ((sqR K n).zero, (sqR K n).zero) :=
        hR n (Nat.lt_succ_self n) hT
      have a := congrArg Prod.fst q
      have e1 : f.1 = (sqR K n).zero := by
        have b : Rm K (single n) n f.1 = f.1 := Rm_none K (single n) n (fun j hj => beq_lt j n hj) f.1
        rw [b] at a; exact a
      have h2 : isZ K F.dz n f.2 = false := by rw [e1, z0] at hz'; exact hz'
      match d, hd with
      | 0, hd0 =>
        have e2 : f.2 = (sqR K n).zero := hd0.2
        rw [e2, z0] at h2; exact Bool.noConfusion h2
      | e + 1, hde =>
        exact Nat.succ_le_succ (count F T n f.2 e hde.2 h2 (fun i hi hTi => (hR' i hi hTi).2))
    | false =>
      show cntT T n + 0 ≤ d
      cases h1 : isZ K F.dz n f.1 with
      | false => exact count F T n f.1 d hd.1 h1 (fun i hi hTi => (hR' i hi hTi).1)
      | true =>
        rw [h1] at hz'
        have h2 : isZ K F.dz n f.2 = false := hz'
        match d, hd with
        | 0, hd0 =>
          have e2 : f.2 = (sqR K n).zero := hd0.2
          rw [e2, z0] at h2; exact Bool.noConfusion h2
        | e + 1, hde =>
          exact Nat.le_succ_of_le (count F T n f.2 e hde.2 h2 (fun i hi hTi => (hR' i hi hTi).2))

/-- Greedy clearing: after step i, the variables j < i that could be cleared without killing g. -/
def grd (F : Fld K) (N : Nat) (g : Sq R N) : Nat → (Nat → Bool)
  | 0 => fun _ => false
  | i + 1 => cond (isZ K F.dz N (Rm K (fun j => grd F N g i j || Nat.beq j i) N g)) (grd F N g i)
      (fun j => grd F N g i j || Nat.beq j i)

theorem grd_step (F : Fld K) (N : Nat) (g : Sq R N) (i : Nat) :
    (isZ K F.dz N (Rm K (fun j => grd K F N g i j || Nat.beq j i) N g) = true ∧ grd K F N g (i + 1) = grd K F N g i) ∨
    (isZ K F.dz N (Rm K (fun j => grd K F N g i j || Nat.beq j i) N g) = false ∧
      grd K F N g (i + 1) = (fun j => grd K F N g i j || Nat.beq j i)) := by
  show (_ ∧ cond (isZ K F.dz N (Rm K (fun j => grd K F N g i j || Nat.beq j i) N g)) (grd K F N g i)
      (fun j => grd K F N g i j || Nat.beq j i) = grd K F N g i) ∨
    (_ ∧ cond (isZ K F.dz N (Rm K (fun j => grd K F N g i j || Nat.beq j i) N g)) (grd K F N g i)
      (fun j => grd K F N g i j || Nat.beq j i) = (fun j => grd K F N g i j || Nat.beq j i))
  cases isZ K F.dz N (Rm K (fun j => grd K F N g i j || Nat.beq j i) N g) with
  | true => exact Or.inl ⟨rfl, rfl⟩
  | false => exact Or.inr ⟨rfl, rfl⟩

theorem grd_mono (F : Fld K) (N : Nat) (g : Sq R N) (i j : Nat) (h : grd K F N g i j = true) : grd K F N g (i + 1) j = true := by
  cases grd_step K F N g i with
  | inl q => rw [q.2]; exact h
  | inr q => rw [q.2]; show (grd K F N g i j || Nat.beq j i) = true; rw [h]; rfl

theorem grd_mono' (F : Fld K) (N : Nat) (g : Sq R N) (i j : Nat) (h : grd K F N g i j = true) : ∀ d, grd K F N g (i + d) j = true
  | 0 => h
  | d + 1 => grd_mono K F N g (i + d) j (grd_mono' F N g i j h d)

theorem grd_nz (F : Fld K) (N : Nat) (g : Sq R N) (hg : isZ K F.dz N g = false) : ∀ i, isZ K F.dz N (Rm K (grd K F N g i) N g) = false
  | 0 => by
    show isZ K F.dz N (Rm K (fun _ => false) N g) = false
    rw [Rm_none K (fun _ => false) N (fun _ _ => rfl) g]; exact hg
  | i + 1 => by
    cases grd_step K F N g i with
    | inl q => rw [q.2]; exact grd_nz F N g hg i
    | inr q => rw [q.2]; exact q.1

theorem grd_kill (F : Fld K) (N : Nat) (g : Sq R N) (i : Nat) (h : grd K F N g (i + 1) i = false) :
    isZ K F.dz N (Rm K (fun j => grd K F N g i j || Nat.beq j i) N g) = true := by
  cases grd_step K F N g i with
  | inl q => exact q.1
  | inr q =>
    rw [q.2] at h
    have h' : (grd K F N g i i || Nat.beq i i) = false := h
    rw [LibAccSqZero.beq_self' i] at h'
    cases e : grd K F N g i i <;> rw [e] at h' <;> exact Bool.noConfusion h'

theorem or_abs (a b c : Bool) (h : c = true → b = true) : ((a || b) || (c || a)) = (a || b) := by
  cases a <;> cases b <;> cases c
  · rfl
  · exact Bool.noConfusion (h rfl)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem isZ_eq (F : Fld K) (n : Nat) (f : Sq R n) (h : isZ K F.dz n f = true) : f = (sqR K n).zero := by
  rw [← zero_eq]; exact isZ_zero K F.dz F.hz n f h

/-- **Greedy clearing leaves at most d variables.** -/
theorem grd_small (F : Fld K) (N : Nat) (g : Sq R N) (d : Nat) (hg : isZ K F.dz N g = false) (hd : degLe K N g d) :
    isZ K F.dz N (Rm K (grd K F N g N) N g) = false ∧ cntT (fun j => !grd K F N g N j) N ≤ d := by
  refine ⟨grd_nz K F N g hg N, ?_⟩
  apply count K F (fun j => !grd K F N g N j) N _ d (Rm_deg K _ N g d hd) (grd_nz K F N g hg N)
  intro i hi hT
  have hZ : grd K F N g N i = false := by
    cases e : grd K F N g N i with
    | false => rfl
    | true => rw [e] at hT; exact Bool.noConfusion hT
  obtain ⟨k, hk⟩ := Nat.le.dest hi
  have hi1 : grd K F N g (i + 1) i = false := by
    cases e : grd K F N g (i + 1) i with
    | false => rfl
    | true => have := grd_mono' K F N g (i + 1) i e k; rw [hk] at this; rw [this] at hZ; exact Bool.noConfusion hZ
  have hsub : ∀ j, grd K F N g i j = true → grd K F N g N j = true := fun j hj => by
    have := grd_mono' K F N g i j hj (k + 1)
    rw [show i + (k + 1) = i + 1 + k by lib_nat, hk] at this; exact this
  have hkill := isZ_eq K F N _ (grd_kill K F N g i hi1)
  rw [Rm_comp K (single i) (grd K F N g N) N g]
  rw [Rm_congr K (fun j => single i j || grd K F N g N j)
      (fun j => (single i j || grd K F N g N j) || (grd K F N g i j || Nat.beq j i)) N
      (fun j _ => (or_abs (Nat.beq j i) (grd K F N g N j) (grd K F N g i j) (hsub j)).symm) g]
  rw [← Rm_comp K (fun j => single i j || grd K F N g N j) (fun j => grd K F N g i j || Nat.beq j i) N g, hkill, Rm_zero]

end LibAccRm

#print axioms LibAccRm.Rm
#print axioms LibAccRm.Rm_zero
#print axioms LibAccRm.Rm_add
#print axioms LibAccRm.Rm_mul
#print axioms LibAccRm.Rm_one
#print axioms LibAccRm.Rm_cst
#print axioms LibAccRm.msk
#print axioms LibAccRm.Rm_lin
#print axioms LibAccRm.Rm_PS
#print axioms LibAccRm.Rm_comp
#print axioms LibAccRm.Rm_congr
#print axioms LibAccRm.Rm_none
#print axioms LibAccRm.Rm_deg
#print axioms LibAccRm.single
#print axioms LibAccRm.cntT
#print axioms LibAccRm.beq_lt
#print axioms LibAccRm.count
#print axioms LibAccRm.grd
#print axioms LibAccRm.grd_step
#print axioms LibAccRm.grd_mono
#print axioms LibAccRm.grd_mono'
#print axioms LibAccRm.grd_nz
#print axioms LibAccRm.grd_kill
#print axioms LibAccRm.or_abs
#print axioms LibAccRm.isZ_eq
#print axioms LibAccRm.grd_small
