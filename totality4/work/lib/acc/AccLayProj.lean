/-
  lib/acc/AccLayProj.lean — T46 shared library, P vs NP cell 5' (round 1073, projecting a bottom gate through a template).
  Fill a length-N input y from a template tau (constants and free bits x_p with p < n): a MOD_6 bottom gate's weighted
  sum on y splits into a constant part and a weighted sum on x with projected weights aP (sw_proj), and the number of
  free bits with a nonzero projected weight mod 6 is at most the number of input wires of the gate (wires_proj).
  So a bottom gate of a circuit on the template inputs becomes a gate on x with no more wires and a shifted constant.
    isF, cpt, yT, aP, nz (definitions); six_pos, sw_gs, gsum_zero', beq_ne, single_lo, beq_self, single, term_split,
    inner_eq, sw_proj, gsum_eq0, md6_sum0, nz_le, one_free, wires_proj
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3OrD
import lib.acc.AccW60ddAnd
namespace LibAccLayProj
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashSum (gsum_add gsum_swap)
open LibAccHashAvg (cX gsum_le)
open LibAccMod2Affine (sw)
open LibAccBinCnf (fillB)

theorem six_pos : 0 < 6 := by decide

/-- the free bit of template position i, if it is j. -/
def isF (τ : Nat → Bool ⊕ Nat) (i j : Nat) : Bool :=
  match τ i with
  | .inl _ => false
  | .inr p => Nat.beq p j

/-- the constant bit of template position i (false if free). -/
def cpt (τ : Nat → Bool ⊕ Nat) (i : Nat) : Bool :=
  match τ i with
  | .inl b => b
  | .inr _ => false

/-- the filled input. -/
def yT (x : Nat → Bool) (τ : Nat → Bool ⊕ Nat) (i : Nat) : Bool := fillB x (τ i)

/-- the projected weight of free bit j. -/
def aP (a : Nat → Nat) (τ : Nat → Bool ⊕ Nat) (N j : Nat) : Nat := gsum (fun i => cond (isF τ i j) (a i) 0) N

theorem sw_gs (a : Nat → Nat) (x : Nat → Bool) : ∀ n, sw a x n = gsum (fun i => cond (x i) (a i) 0) n
  | 0 => rfl
  | n + 1 => by
    show sw a x n + _ = gsum _ n + _
    rw [sw_gs a x n]

theorem gsum_zero' (f : Nat → Nat) (hf : ∀ i, f i = 0) : ∀ N, gsum f N = 0
  | 0 => rfl
  | N + 1 => by show gsum f N + f N = 0; rw [gsum_zero' f hf N, hf N]

theorem beq_ne {p j : Nat} (h : p ≠ j) : Nat.beq p j = false := by
  cases e : Nat.beq p j with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem single_lo (p : Nat) (q : Nat → Bool) (c : Nat) : ∀ n, n ≤ p → gsum (fun j => cond (Nat.beq p j && q j) c 0) n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show gsum _ n + cond (Nat.beq p n && q n) c 0 = 0
    rw [single_lo p q c n (Nat.le_of_succ_le h), beq_ne (Nat.ne_of_gt h)]
    rfl

/-- **A sum with one live index.** -/
theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem single (p : Nat) (q : Nat → Bool) (c : Nat) : ∀ n, p < n → gsum (fun j => cond (Nat.beq p j && q j) c 0) n = cond (q p) c 0
  | 0, h => absurd h (Nat.not_lt_zero p)
  | n + 1, h => by
    show gsum _ n + cond (Nat.beq p n && q n) c 0 = _
    match Nat.lt_or_ge p n with
    | .inl l =>
      rw [single p q c n l, beq_ne (Nat.ne_of_lt l)]
      rfl
    | .inr g =>
      have e : p = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [single_lo p q c n (Nat.le_of_eq e.symm), e]
      have b : Nat.beq n n = true := beq_self n
      rw [b, Nat.zero_add]
      rfl

theorem term_split (x : Nat → Bool) (τ : Nat → Bool ⊕ Nat) (a : Nat → Nat) (n i : Nat)
    (hτ : ∀ p, τ i = .inr p → p < n) :
    cond (yT x τ i) (a i) 0 = cond (cpt τ i) (a i) 0 + gsum (fun j => cond (isF τ i j && x j) (a i) 0) n := by
  unfold yT cpt isF
  cases e : τ i with
  | inl b =>
    have z : gsum (fun j => cond (false && x j) (a i) 0) n = 0 := gsum_zero' _ (fun _ => rfl) n
    show cond b (a i) 0 = cond b (a i) 0 + gsum (fun j => cond (false && x j) (a i) 0) n
    rw [z]; rfl
  | inr p =>
    show cond (x p) (a i) 0 = 0 + gsum (fun j => cond (Nat.beq p j && x j) (a i) 0) n
    rw [single p x (a i) n (hτ p e), Nat.zero_add]

theorem inner_eq (x : Nat → Bool) (τ : Nat → Bool ⊕ Nat) (a : Nat → Nat) (N j : Nat) :
    gsum (fun i => cond (isF τ i j && x j) (a i) 0) N = cond (x j) (aP a τ N j) 0 := by
  cases x j
  · show gsum (fun i => cond (isF τ i j && false) (a i) 0) N = 0
    exact gsum_zero' _ (fun i => by cases isF τ i j <;> rfl) N
  · show gsum (fun i => cond (isF τ i j && true) (a i) 0) N = gsum (fun i => cond (isF τ i j) (a i) 0) N
    exact gsum_congr _ _ N (fun i _ => by cases isF τ i j <;> rfl)

/-- **Projection of a weighted sum:** filling a template splits it into a constant part and a sum over the free
    bits with weights aP (every free index below n). -/
theorem sw_proj (x : Nat → Bool) (τ : Nat → Bool ⊕ Nat) (a : Nat → Nat) (N n : Nat)
    (hτ : ∀ i, i < N → ∀ p, τ i = .inr p → p < n) :
    sw a (yT x τ) N = sw a (cpt τ) N + sw (aP a τ N) x n := by
  rw [sw_gs, sw_gs, sw_gs]
  rw [gsum_congr _ (fun i => cond (cpt τ i) (a i) 0 + gsum (fun j => cond (isF τ i j && x j) (a i) 0) n) N
    (fun i hi => term_split x τ a n i (hτ i hi)), gsum_add, gsum_swap]
  rw [gsum_congr (fun j => gsum (fun i => cond (isF τ i j && x j) (a i) 0) N) (fun j => cond (x j) (aP a τ N j) 0) n
    (fun j _ => inner_eq x τ a N j)]

/-- nonzero mod 6. -/
def nz (a : Nat → Nat) (j : Nat) : Bool := !(Nat.beq (md 6 (a j)) 0)

theorem gsum_eq0 (f : Nat → Nat) : ∀ N, gsum f N = 0 → ∀ i, i < N → f i = 0
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | N + 1, h, i, hi => by
    have h' : gsum f N + f N = 0 := h
    have a : gsum f N = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h'))
    have b : f N = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h'))
    match Nat.lt_or_ge i N with
    | .inl l => exact gsum_eq0 f N a i l
    | .inr g => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) g]; exact b

theorem md6_sum0 (f : Nat → Nat) : ∀ N, (∀ i, i < N → md 6 (f i) = 0) → md 6 (gsum f N) = 0
  | 0, _ => by show md 6 0 = 0; exact md_of_lt six_pos (show 0 < 6 by decide)
  | N + 1, h => by
    show md 6 (gsum f N + f N) = 0
    rw [LibMod.md_add six_pos, md6_sum0 f N (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]
    rfl

theorem nz_le (τ : Nat → Bool ⊕ Nat) (a : Nat → Nat) (N j : Nat) :
    ind (nz (aP a τ N) j) ≤ gsum (fun i => ind (isF τ i j && nz a i)) N := by
  cases e : gsum (fun i => ind (isF τ i j && nz a i)) N with
  | succ q =>
    have u : ind (nz (aP a τ N) j) ≤ 1 := by cases nz (aP a τ N) j <;> decide
    exact Nat.le_trans u (Nat.succ_le_succ (Nat.zero_le q))
  | zero =>
    have z := gsum_eq0 _ N e
    have m0 : md 6 (aP a τ N j) = 0 := md6_sum0 _ N (fun i hi => by
      have zi := z i hi
      cases ef : isF τ i j with
      | false => show md 6 0 = 0; rfl
      | true =>
        rw [ef] at zi
        have q : nz a i = false := by
          cases eq : nz a i with
          | false => rfl
          | true => rw [eq] at zi; exact absurd zi (fun w => Nat.noConfusion w)
        show md 6 (a i) = 0
        cases eb : Nat.beq (md 6 (a i)) 0 with
        | true => exact Nat.eq_of_beq_eq_true eb
        | false => unfold nz at q; rw [eb] at q; exact absurd q (fun w => Bool.noConfusion w))
    show ind (!(Nat.beq (md 6 (aP a τ N j)) 0)) ≤ 0
    rw [m0]; exact Nat.le_refl 0

theorem one_free (τ : Nat → Bool ⊕ Nat) (i : Nat) (q : Bool) : ∀ n, gsum (fun j => ind (isF τ i j && q)) n ≤ ind q := by
  intro n
  cases e : τ i with
  | inl b =>
    have z : gsum (fun j => ind (isF τ i j && q)) n = 0 := gsum_zero' _ (fun j => by unfold isF; rw [e]; rfl) n
    rw [z]; exact Nat.zero_le _
  | inr p =>
    have c : gsum (fun j => ind (isF τ i j && q)) n = gsum (fun j => cond (Nat.beq p j && q) 1 0) n :=
      gsum_congr _ _ n (fun j _ => by unfold isF; rw [e]; rfl)
    rw [c]
    match Nat.lt_or_ge p n with
    | .inl l => exact Nat.le_of_eq (single p (fun _ => q) 1 n l)
    | .inr g => rw [single_lo p (fun _ => q) 1 n g]; exact Nat.zero_le _

/-- **Projection does not add wires.** -/
theorem wires_proj (τ : Nat → Bool ⊕ Nat) (a : Nat → Nat) (N n : Nat) :
    cX (nz (aP a τ N)) n ≤ cX (nz a) N := by
  refine Nat.le_trans (gsum_le _ _ n (fun j _ => nz_le τ a N j)) ?_
  rw [gsum_swap]
  exact gsum_le _ _ N (fun i _ => one_free τ i (nz a i) n)

end LibAccLayProj

#print axioms LibAccLayProj.six_pos
#print axioms LibAccLayProj.sw_gs
#print axioms LibAccLayProj.gsum_zero'
#print axioms LibAccLayProj.beq_ne
#print axioms LibAccLayProj.single_lo
#print axioms LibAccLayProj.beq_self
#print axioms LibAccLayProj.single
#print axioms LibAccLayProj.term_split
#print axioms LibAccLayProj.inner_eq
#print axioms LibAccLayProj.sw_proj
#print axioms LibAccLayProj.gsum_eq0
#print axioms LibAccLayProj.md6_sum0
#print axioms LibAccLayProj.nz_le
#print axioms LibAccLayProj.one_free
#print axioms LibAccLayProj.wires_proj
