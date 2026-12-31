/-
  ym/BoxPiv — T45, CL1-b3 (Band0, region of BandP, step 47m-15k): the pivots of the antiperiodic box against those of the periodic one.
  The site (t, y), t ≤ N, y < V, has the number V t + y, so the slice of time 0 comes last in the order of ym/PivAdd.  F_σ(f) is the form
  Σ_{t ≤ N} (|f_{t+1} − f_t|² + A(f_t)) with f_{N+1} = f_0 (periodic) or − f_0 (antiperiodic).
    dm         time and place of a number, by recursion (no division)
    mv         the shift of ym/ModeSum is a triangular matrix in this order, and the moved periodic field closes up as an antiperiodic one
    ratio      **∏ p_i(antiperiodic) ≤ ∏_k (1 + 4 e_k (1 + ε ν)) · (1 + ε (1 + C) ν)^n · ∏ p_i(periodic)**, e_k = 1 / dt(m_k), n = V (N + 1)
  HYPOTHESES: rational vectors u_k with the relations of an orthogonal basis; |A(g) − Σ_k ρ_k m_k ⟨u_k, g⟩²| ≤ ε |g|²; |f|² ≤ ν F(f) for the periodic form; the shift
  is bounded, |f + M f|² ≤ C |f|².  With ε → 0 the right side becomes the product of ym/TwBox and ym/MassUp.  Such vectors for the box are not constructed here, and
  the gauge is not treated.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ModeSum

namespace BoxPiv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussLoss (tw fo dt)
open RingDet (fr)
open PivFun (su mf Is)
open PivAdd (PD pd)
open ModeSum

/-! ## numbers -/

def pick {α : Type} {p : Prop} (a b : α) : Decidable p → α
  | isTrue _ => a
  | isFalse _ => b

theorem pick_t {α : Type} {p : Prop} (a b : α) (h : p) : ∀ d : Decidable p, pick a b d = a
  | isTrue _ => rfl
  | isFalse k => absurd h k

theorem pick_f {α : Type} {p : Prop} (a b : α) (h : ¬ p) : ∀ d : Decidable p, pick a b d = b
  | isTrue k => absurd k h
  | isFalse _ => rfl

/-- (time, place) -/
def dm (V : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | i + 1 => pick ((dm V i).1, (dm V i).2 + 1) ((dm V i).1 + 1, 0) (Nat.decLt ((dm V i).2 + 1) V)

theorem dm_y (V t : Nat) (h0 : 0 < V → dm V (V * t) = (t, 0)) : ∀ y : Nat, y < V → dm V (V * t + y) = (t, y)
  | 0, h => h0 h
  | y + 1, h => by
    show pick ((dm V (V * t + y)).1, (dm V (V * t + y)).2 + 1) ((dm V (V * t + y)).1 + 1, 0) (Nat.decLt ((dm V (V * t + y)).2 + 1) V) = (t, y + 1)
    rw [dm_y V t h0 y (Nat.lt_of_succ_lt h)]
    exact pick_t _ _ h _

theorem dm_t : ∀ (V t : Nat), 0 < V → dm V (V * t) = (t, 0)
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, 0, _ => rfl
  | v + 1, t + 1, _ => by
    show pick ((dm (v + 1) ((v + 1) * t + v)).1, (dm (v + 1) ((v + 1) * t + v)).2 + 1) ((dm (v + 1) ((v + 1) * t + v)).1 + 1, 0) (Nat.decLt ((dm (v + 1) ((v + 1) * t + v)).2 + 1) (v + 1)) = (t + 1, 0)
    rw [dm_y (v + 1) t (dm_t (v + 1) t) v (Nat.lt_succ_self v)]
    exact pick_f _ _ (Nat.lt_irrefl (v + 1)) _

theorem dm_eq (V t y : Nat) (h : y < V) : dm V (V * t + y) = (t, y) := dm_y V t (dm_t V t) y h

/-- a finite choice -/
theorem fin {α : Type} (x0 : α) (P : Nat → α → Prop) : ∀ V : Nat, (∀ k, k < V → ∃ x, P k x) → ∃ f : Nat → α, ∀ k, k < V → P k (f k)
  | 0, _ => ⟨fun _ => x0, fun k h => absurd h (Nat.not_lt_zero k)⟩
  | V + 1, h => by
    obtain ⟨f, hf⟩ := fin x0 P V (fun k hk => h k (Nat.lt_succ_of_lt hk))
    obtain ⟨x, hx⟩ := h V (Nat.lt_succ_self V)
    refine ⟨fun k => pick (f k) x (Nat.decLt k V), fun k hk => ?_⟩
    show P k (pick (f k) x (Nat.decLt k V))
    cases Nat.lt_or_ge k V with
    | inl l =>
      rw [pick_t _ _ l]
      exact hf k l
    | inr l =>
      have e : k = V := Nat.le_antisymm (Nat.le_of_lt_succ hk) l
      rw [pick_f _ _ (Nat.not_lt_of_ge l), e]
      exact hx

/-! ## sums over the box -/

theorem su_spl (a : Nat) (g : Nat → Q) : ∀ b : Nat, su (a + b) g = ratR.add (su b (fun i => g (a + i))) (su a g)
  | 0 => by
    show su a g = ratR.add ratR.zero (su a g)
    generalize su a g = z
    lib_ring
  | b + 1 => by
    show ratR.add (g (a + b)) (su (a + b) g) = ratR.add (ratR.add (g (a + b)) (su b (fun i => g (a + i)))) (su a g)
    rw [su_spl a g b]
    exact (ratR.add_assoc _ _ _).symm

theorem su_blk (V : Nat) (g : Nat → Q) : ∀ T : Nat, su (V * T) g = su T (fun t => su V (fun y => g (V * t + y)))
  | 0 => rfl
  | T + 1 => by
    show su (V * T + V) g = ratR.add (su V (fun y => g (V * T + y))) (su T (fun t => su V (fun y => g (V * t + y))))
    rw [su_spl, su_blk V g T]

/-- a sum with a vanishing tail -/
theorem su_low (V r : Nat) (g : Nat → Q) (h : ∀ i, g (V + i) = ratR.zero) : su (V + r) g = su V g := by
  rw [su_spl, su_ext r _ (fun _ => ratR.zero) (fun i _ => h i), su_zero]
  generalize su V g = z
  lib_ring

theorem su_le : ∀ (n : Nat) (f g : Nat → Q), (∀ i, i < n → ratO.le (f i) (g i)) → ratO.le (su n f) (su n g)
  | 0, _, _, _ => ratO.le_refl _
  | n + 1, f, g, h => by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (h n (Nat.lt_succ_self n))) (to_sub ratR ratO _ _ (su_le n f g (fun i hi => h i (Nat.lt_succ_of_lt hi))))) ?_
    show ratR.add (ratR.add (g n) (su n g)) (ratR.neg (ratR.add (f n) (su n f))) = _
    generalize su n g = a
    generalize su n f = b
    lib_ring

/-! ## the fields -/

section
variable (V N : Nat)

/-- the periodic field -/
def pf (f : Nat → Q) (t : Nat) : Nat → Q := pick (fun y => f (V * t + y)) (fun y => f (V * 0 + y)) (Nat.decLt t (N + 1))

/-- the antiperiodic field -/
def af (f : Nat → Q) (t : Nat) : Nat → Q := pick (fun y => f (V * t + y)) (fun y => ratR.neg (f (V * 0 + y))) (Nat.decLt t (N + 1))

theorem pf_t (f : Nat → Q) (t : Nat) (h : t < N + 1) : pf V N f t = fun y => f (V * t + y) := pick_t _ _ h _
theorem af_t (f : Nat → Q) (t : Nat) (h : t < N + 1) : af V N f t = fun y => f (V * t + y) := pick_t _ _ h _
theorem pf_e (f : Nat → Q) : pf V N f (N + 1) = fun y => f (V * 0 + y) := pick_f _ _ (Nat.lt_irrefl _) _
theorem af_e (f : Nat → Q) : af V N f (N + 1) = fun y => ratR.neg (f (V * 0 + y)) := pick_f _ _ (Nat.lt_irrefl _) _

theorem pf_c (f : Nat → Q) : pf V N f (N + 1) = pf V N f 0 := (pf_e V N f).trans (pf_t V N f 0 (Nat.succ_pos N)).symm

/-- |f|² over the box -/
def nn (f : Nat → Nat → Q) : Q := su (N + 1) (fun t => su V (fun y => ratR.mul (f t y) (f t y)))

theorem nn_pf (f : Nat → Q) : nn V N (pf V N f) = su (V * (N + 1)) (fun i => ratR.mul (f i) (f i)) := by
  rw [su_blk]
  exact su_ext _ _ _ (fun t ht => by rw [pf_t V N f t ht])

theorem nn_af (f : Nat → Q) : nn V N (af V N f) = su (V * (N + 1)) (fun i => ratR.mul (f i) (f i)) := by
  rw [su_blk]
  exact su_ext _ _ _ (fun t ht => by rw [af_t V N f t ht])

theorem bx_ext (A : (Nat → Q) → Q) (hA : ∀ g h : Nat → Q, (∀ y, y < V → g y = h y) → A g = A h) (f g : Nat → Nat → Q) (h : ∀ t, t < N + 2 → ∀ y, y < V → f t y = g t y) :
    bx V A f N = bx V A g N := by
  unfold bx
  refine su_ext _ _ _ (fun t ht => ?_)
  have h1 := h t (Nat.lt_succ_of_lt ht)
  have h2 := h (t + 1) (Nat.succ_lt_succ ht)
  rw [hA (f t) (g t) h1, su_ext V _ (fun y => ratR.mul (ratR.add (g (t + 1) y) (ratR.neg (g t y))) (ratR.add (g (t + 1) y) (ratR.neg (g t y)))) (fun y hy => by rw [h1 y hy, h2 y hy])]

/-- two potentials -/
theorem bx_le (A B : (Nat → Q) → Q) (ε : Q) (h : ∀ g, ratO.le (A g) (ratR.add (B g) (ratR.mul ε (su V (fun y => ratR.mul (g y) (g y)))))) (f : Nat → Nat → Q) :
    ratO.le (bx V A f N) (ratR.add (bx V B f N) (ratR.mul ε (nn V N f))) := by
  have e : ratR.add (bx V B f N) (ratR.mul ε (nn V N f)) = su (N + 1) (fun t => ratR.add (ratR.add (su V (fun y => ratR.mul (ratR.add (f (t + 1) y) (ratR.neg (f t y))) (ratR.add (f (t + 1) y) (ratR.neg (f t y))))) (B (f t))) (ratR.mul ε (su V (fun y => ratR.mul (f t y) (f t y))))) := by
    rw [su_add, su_mul]
    rfl
  rw [e]
  refine su_le _ _ _ (fun t _ => of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (h (f t))) ?_)
  generalize su V (fun y => ratR.mul (ratR.add (f (t + 1) y) (ratR.neg (f t y))) (ratR.add (f (t + 1) y) (ratR.neg (f t y)))) = a
  generalize su V (fun y => ratR.mul (f t y) (f t y)) = b
  lib_ring

/-! ## the shift as a matrix -/

variable (u : Nat → Nat → Q) (ρ : Nat → Q) (s : Nat → Nat → Q)

def mt (i j : Nat) : Q := pick (su V (fun k => ratR.mul (ratR.mul (ρ k) (s k (dm V i).1)) (ratR.mul (u k j) (u k (dm V i).2)))) ratR.zero (Nat.decLt j V)

variable (s0 : ∀ k, k < V → s k 0 = ratR.zero)

include s0 in
theorem mt_0 (y : Nat) (hy : y < V) (j : Nat) : mt V u ρ s (V * 0 + y) j = ratR.zero := by
  unfold mt
  rw [dm_eq V 0 y hy]
  cases Nat.lt_or_ge j V with
  | inl l =>
    rw [pick_t _ _ l, su_ext V _ (fun _ => ratR.zero) (fun k hk => by
      show ratR.mul (ratR.mul (ρ k) (s k 0)) (ratR.mul (u k j) (u k y)) = ratR.zero
      rw [s0 k hk]
      lib_ring)]
    exact su_zero V
  | inr l => exact pick_f _ _ (Nat.not_lt_of_ge l) _

include s0 in
/-- the slice 0 is not moved -/
theorem mf_0 (f : Nat → Q) (y : Nat) (hy : y < V) : mf (mt V u ρ s) f (V * 0 + y) = f (V * 0 + y) := by
  unfold mf
  rw [su_ext _ _ (fun _ => ratR.zero) (fun j _ => by
    rw [mt_0 V u ρ s s0 y hy j]
    lib_ring), su_zero]
  generalize f (V * 0 + y) = z
  lib_ring

include s0 in
/-- **the matrix gives the shift of ym/ModeSum** -/
theorem mf_mo (f : Nat → Q) (t y : Nat) (ht : t < N + 1) (hy : y < V) : mf (mt V u ρ s) f (V * t + y) = mo V u ρ s (pf V N f) t y := by
  unfold mo
  rw [pf_t V N f t ht, pf_t V N f 0 (Nat.succ_pos N)]
  cases t with
  | zero =>
    rw [mf_0 V u ρ s s0 f y hy, su_ext V (fun k => ratR.mul (ratR.mul (ρ k) (ratR.mul (am V u k (fun y => f (V * 0 + y))) (s k 0))) (u k y)) (fun _ => ratR.zero) (fun k hk => by
      rw [s0 k hk]
      generalize am V u k (fun y => f (V * 0 + y)) = z
      lib_ring), su_zero]
    dsimp only
    generalize f (V * 0 + y) = z
    lib_ring
  | succ t =>
    show ratR.add (f (V * (t + 1) + y)) (su (V * (t + 1) + y) (fun j => ratR.mul (mt V u ρ s (V * (t + 1) + y) j) (f j))) = ratR.add (f (V * (t + 1) + y)) _
    refine congrArg (ratR.add (f (V * (t + 1) + y))) ?_
    have e : ∀ F : Nat → Q, su (V * (t + 1) + y) F = su (V + (V * t + y)) F := fun F => by
      have q : V * (t + 1) + y = V + (V * t + y) := by
        show V * t + V + y = V + (V * t + y)
        lib_nat
      rw [q]
    rw [e, su_low V _ _ (fun i => by
      show ratR.mul (mt V u ρ s (V * (t + 1) + y) (V + i)) (f (V + i)) = ratR.zero
      unfold mt
      rw [pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right V i))]
      lib_ring), su_ext V _ (fun j => su V (fun k => ratR.mul (ratR.mul (ratR.mul (ρ k) (s k (t + 1))) (u k y)) (ratR.mul (u k j) (f (V * 0 + j))))) (fun j hj => ?_), su_swap]
    · refine su_ext V _ _ (fun k _ => ?_)
      rw [su_mul]
      show ratR.mul _ (am V u k (fun y => f (V * 0 + y))) = _
      generalize am V u k (fun y => f (V * 0 + y)) = z
      lib_ring
    · have z : V * 0 + j = j := Nat.zero_add j
      rw [z]
      unfold mt
      rw [pick_t _ _ hj, dm_eq V (t + 1) y hy, ratR.mul_comm, ← su_mul]
      refine su_ext V _ _ (fun k _ => ?_)
      dsimp only
      lib_ring

variable (C : ∀ (g : Nat → Q) (y : Nat), y < V → su V (fun k => ratR.mul (ratR.mul (ρ k) (am V u k g)) (u k y)) = g y) (s2 : ∀ k, k < V → s k (N + 1) = ratR.neg (tw ratR))

include s0 C s2 in
/-- **the moved periodic field is antiperiodic** -/
theorem mo_af (f : Nat → Q) (t : Nat) (ht : t < N + 2) (y : Nat) (hy : y < V) : mo V u ρ s (pf V N f) t y = af V N (mf (mt V u ρ s) f) t y := by
  cases Nat.lt_or_ge t (N + 1) with
  | inl l =>
    rw [af_t V N _ t l]
    exact (mf_mo V N u ρ s s0 f t y l hy).symm
  | inr l =>
    have e : t = N + 1 := Nat.le_antisymm (Nat.le_of_lt_succ ht) l
    rw [e, af_e]
    show _ = ratR.neg (mf (mt V u ρ s) f (V * 0 + y))
    rw [mf_0 V u ρ s s0 f y hy]
    unfold mo
    rw [pf_e, pf_t V N f 0 (Nat.succ_pos N), su_ext V _ (fun k => ratR.mul (ratR.neg (tw ratR)) (ratR.mul (ratR.mul (ρ k) (am V u k (fun y => f (V * 0 + y)))) (u k y))) (fun k hk => by
      rw [s2 k hk]
      generalize am V u k (fun y => f (V * 0 + y)) = z
      generalize tw ratR = z'
      lib_ring), su_mul, C (fun y => f (V * 0 + y)) y hy]
    dsimp only
    generalize f (V * 0 + y) = z
    unfold tw
    lib_ring
end

/-! ## the ratio -/

section
variable (V N : Nat) (u : Nat → Nat → Q) (ρ ρ' m : Nat → Q) (e : Nat → Q)

/-- the coefficients of ⟨u_k, f_0⟩ -/
def bk (k i : Nat) : Q := pick (u k i) ratR.zero (Nat.decLt i V)

theorem bk_am (f : Nat → Q) (k : Nat) : su (V * (N + 1)) (fun i => ratR.mul (bk V u k i) (f i)) = am V u k (pf V N f 0) := by
  have q : V * (N + 1) = V + V * N := Nat.add_comm _ _
  rw [q, su_low V _ _ (fun i => by
    show ratR.mul (bk V u k (V + i)) (f (V + i)) = ratR.zero
    unfold bk
    rw [pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right V i))]
    lib_ring), pf_t V N f 0 (Nat.succ_pos N)]
  refine su_ext V _ _ (fun i hi => ?_)
  have z : V * 0 + i = i := Nat.zero_add i
  show ratR.mul (bk V u k i) (f i) = ratR.mul (u k i) (f (V * 0 + i))
  rw [z]
  unfold bk
  rw [pick_t _ _ hi]

/-- one square for each mode -/
def ls (w d : Nat → Q) (γ : Q) : Nat → List ((Nat → Q) × Q × Q)
  | 0 => []
  | k + 1 => (bk V u k, ratR.mul (w k) (ρ k), ratR.mul (ratR.mul (ρ' k) (d k)) γ) :: ls w d γ k

theorem ls_mem (w d : Nat → Q) (γ : Q) (P : (Nat → Q) × Q × Q → Prop) : ∀ K, (∀ k, k < K → P (bk V u k, ratR.mul (w k) (ρ k), ratR.mul (ratR.mul (ρ' k) (d k)) γ)) → ∀ a, a ∈ ls V u ρ ρ' w d γ K → P a
  | 0, _, _, h => nomatch h
  | k + 1, q, a, h => by
    cases h with
    | head => exact q k (Nat.lt_succ_self k)
    | tail _ h' => exact ls_mem w d γ P k (fun i hi => q i (Nat.lt_succ_of_lt hi)) a h'

theorem ls_sf (w d : Nat → Q) (γ : Q) (f : Nat → Q) : ∀ K, PivFun.sf (V * (N + 1)) f (ls V u ρ ρ' w d γ K) = su K (fun k => ratR.mul (w k) (ratR.mul (ρ k) (ratR.mul (am V u k (pf V N f 0)) (am V u k (pf V N f 0)))))
  | 0 => rfl
  | k + 1 => by
    show ratR.add (ratR.mul (ratR.mul (w k) (ρ k)) (ratR.mul (su (V * (N + 1)) (fun i => ratR.mul (bk V u k i) (f i))) (su (V * (N + 1)) (fun i => ratR.mul (bk V u k i) (f i))))) (PivFun.sf (V * (N + 1)) f (ls V u ρ ρ' w d γ k)) = ratR.add _ (su k _)
    rw [ls_sf w d γ f k, bk_am]
    refine congrArg (fun z => ratR.add z _) ?_
    exact ratR.mul_assoc _ _ _

theorem ls_ff (w d : Nat → Q) (γ : Q) : ∀ K, (∀ k, k < K → ratR.mul (ρ k) (ρ' k) = ratR.one ∧ ratR.mul (w k) (d k) = ratR.mul (fo ratR) (e k)) →
    PivFun.ff (ls V u ρ ρ' w d γ K) = PivGau.pr (fun k => ratR.add ratR.one (ratR.mul (ratR.mul (fo ratR) (e k)) γ)) K
  | 0, _ => rfl
  | k + 1, h => by
    show ratR.mul (ratR.add ratR.one (ratR.mul (ratR.mul (w k) (ρ k)) (ratR.mul (ratR.mul (ρ' k) (d k)) γ))) (PivFun.ff (ls V u ρ ρ' w d γ k)) = ratR.mul (ratR.add ratR.one (ratR.mul (ratR.mul (fo ratR) (e k)) γ)) _
    obtain ⟨a, b⟩ := h k (Nat.lt_succ_self k)
    have q : ratR.mul (ratR.mul (w k) (ρ k)) (ratR.mul (ratR.mul (ρ' k) (d k)) γ) = ratR.mul (ratR.mul (ratR.mul (ρ k) (ρ' k)) (ratR.mul (w k) (d k))) γ := by lib_ring
    rw [ls_ff w d γ k (fun i hi => h i (Nat.lt_succ_of_lt hi)), q, a, b, ratR.one_mul]

variable (P : ∀ g : Nat → Q, su V (fun y => ratR.mul (g y) (g y)) = su V (fun k => ratR.mul (ρ k) (ratR.mul (am V u k g) (am V u k g))))
  (Or : ∀ (c : Nat → Q) (j : Nat), j < V → am V u j (fun y => su V (fun k => ratR.mul (ratR.mul (ρ k) (c k)) (u k y))) = c j)
  (Co : ∀ (g : Nat → Q) (y : Nat), y < V → su V (fun k => ratR.mul (ratR.mul (ρ k) (am V u k g)) (u k y)) = g y)
  (hρ : ∀ k, k < V → ratO.le ratR.zero (ρ k)) (hρ' : ∀ k, k < V → ratO.le ratR.zero (ρ' k)) (rr : ∀ k, k < V → ratR.mul (ρ k) (ρ' k) = ratR.one)
  (hm : ∀ k, k < V → ratO.le ratR.zero (m k))
  (A : (Nat → Q) → Q) (ε ν C : Q) (ε0 : ratO.le ratR.zero ε) (ν0 : ratO.le ratR.zero ν) (C0 : ratO.le ratR.zero C)
  (A1 : ∀ g, ratO.le (A g) (ratR.add (pot V u ρ m g) (ratR.mul ε (su V (fun y => ratR.mul (g y) (g y))))))
  (A2 : ∀ g, ratO.le (pot V u ρ m g) (ratR.add (A g) (ratR.mul ε (su V (fun y => ratR.mul (g y) (g y))))))
  (hν : ∀ f : Nat → Q, ratO.le (su (V * (N + 1)) (fun i => ratR.mul (f i) (f i))) (ratR.mul ν (bx V A (pf V N f) N)))
  (s : Nat → Nat → Q) (w d : Nat → Q) (s0 : ∀ k, k < V → s k 0 = ratR.zero) (s2 : ∀ k, k < V → s k (N + 1) = ratR.neg (tw ratR))
  (w0 : ∀ k, k < V → ratO.le ratR.zero (w k)) (d0 : ∀ k, k < V → ratO.le ratR.zero (d k)) (wd : ∀ k, k < V → ratR.mul (w k) (d k) = ratR.mul (fo ratR) (e k))
  (hs : ∀ k, k < V → Good (s k) (w k) (d k) (m k) N)
  (hC : ∀ f : Nat → Q, ratO.le (su (V * (N + 1)) (fun i => ratR.mul (mf (mt V u ρ s) f i) (mf (mt V u ρ s) f i))) (ratR.mul C (su (V * (N + 1)) (fun i => ratR.mul (f i) (f i)))))

theorem pot_ext (g h : Nat → Q) (k : ∀ y, y < V → g y = h y) : pot V u ρ m g = pot V u ρ m h := by
  have a : ∀ j, am V u j g = am V u j h := fun j => su_ext V _ _ (fun y hy => by rw [k y hy])
  unfold pot
  exact su_ext V _ _ (fun j _ => by rw [a j])

set_option maxHeartbeats 4000000 in
include P Or Co hρ hρ' rr hm ε0 ν0 C0 A1 A2 hν s0 s2 w0 d0 wd hs hC in
/-- **the ratio of the products of the pivots of the two boxes** -/
theorem ratio (D E : PD (V * (N + 1))) (hD : Is (V * (N + 1)) D (fun f => bx V A (pf V N f) N)) (hE : Is (V * (N + 1)) E (fun f => bx V A (af V N f) N)) :
    ratO.le (pd (V * (N + 1)) E) (ratR.mul (ratR.mul (PivGau.pr (fun k => ratR.add ratR.one (ratR.mul (ratR.mul (fo ratR) (e k)) (ratR.add ratR.one (ratR.mul ε ν)))) V)
      (PivGau.pc (ratR.add ratR.one (ratR.mul (ratR.mul ε (ratR.add ratR.one C)) ν)) (V * (N + 1)))) (pd (V * (N + 1)) D)) := by
  have o1 := GaussPos.one_nn ratR ratO
  have γ0 := nn_add ratR ratO _ _ o1 (ratO.mul_nonneg _ _ ε0 ν0)
  have pe := pot_ext V u ρ m
  rw [← ls_ff V u ρ ρ' e w d (ratR.add ratR.one (ratR.mul ε ν)) V (fun k hk => ⟨rr k hk, wd k hk⟩)]
  refine PivFun.ratio (V * (N + 1)) D E _ _ hD hE (mt V u ρ s) (ls V u ρ ρ' w d (ratR.add ratR.one (ratR.mul ε ν)) V) (ls_mem V u ρ ρ' w d _ _ V (fun k hk => ?_)) _ ν (ratO.mul_nonneg _ _ ε0 (nn_add ratR ratO _ _ o1 C0)) ν0 hν (fun f => ?_)
  · refine ⟨ratO.mul_nonneg _ _ (w0 k hk) (hρ k hk), ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (hρ' k hk) (d0 k hk)) γ0, fun f => ?_⟩
    show ratO.le (ratR.mul (su (V * (N + 1)) (fun i => ratR.mul (bk V u k i) (f i))) (su (V * (N + 1)) (fun i => ratR.mul (bk V u k i) (f i)))) (ratR.mul (ratR.mul (ratR.mul (ρ' k) (d k)) (ratR.add ratR.one (ratR.mul ε ν))) (bx V A (pf V N f) N))
    rw [bk_am]
    have q1 := (main V u ρ m P Or hρ hm N s w d d0 hs (pf V N f) (pf_c V N f)).2 k hk
    have q2 := bx_le V N (pot V u ρ m) A ε A2 (pf V N f)
    rw [nn_pf] at q2
    have q3 := hν f
    generalize bx V (pot V u ρ m) (pf V N f) N = B at q1 q2
    generalize bx V A (pf V N f) N = B' at q2 q3 ⊢
    generalize su (V * (N + 1)) (fun i => ratR.mul (f i) (f i)) = n2 at q2 q3
    generalize am V u k (pf V N f 0) = a at q1 ⊢
    have r1 := ratO.mul_nonneg _ _ (hρ' k hk) (to_sub ratR ratO _ _ q1)
    have r2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (hρ' k hk) (d0 k hk)) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ q2) (ratO.mul_nonneg _ _ ε0 (to_sub ratR ratO _ _ q3)))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ r1 r2) ?_
    have z : ratR.mul (ρ' k) (ratR.add (ratR.mul (d k) B) (ratR.neg (ratR.mul (ρ k) (ratR.mul a a)))) = ratR.add (ratR.mul (ratR.mul (ρ' k) (d k)) B) (ratR.neg (ratR.mul (ratR.mul (ρ k) (ρ' k)) (ratR.mul a a))) := by lib_ring
    rw [z, rr k hk]
    lib_ring
  · show ratO.le (bx V A (af V N (mf (mt V u ρ s) f)) N) (ratR.add (ratR.add (bx V A (pf V N f) N) (PivFun.sf (V * (N + 1)) f (ls V u ρ ρ' w d (ratR.add ratR.one (ratR.mul ε ν)) V))) (ratR.mul (ratR.mul ε (ratR.add ratR.one C)) (su (V * (N + 1)) (fun i => ratR.mul (f i) (f i)))))
    rw [ls_sf]
    have q1 := bx_le V N A (pot V u ρ m) ε A1 (af V N (mf (mt V u ρ s) f))
    rw [nn_af, ← bx_ext V N (pot V u ρ m) pe (mo V u ρ s (pf V N f)) (af V N (mf (mt V u ρ s) f)) (fun t ht y hy => mo_af V N u ρ s s0 Co s2 f t ht y hy),
      (main V u ρ m P Or hρ hm N s w d d0 hs (pf V N f) (pf_c V N f)).1] at q1
    have q2 := bx_le V N (pot V u ρ m) A ε A2 (pf V N f)
    rw [nn_pf] at q2
    have q3 := hC f
    generalize su V (fun k => ratR.mul (w k) (ratR.mul (ρ k) (ratR.mul (am V u k (pf V N f 0)) (am V u k (pf V N f 0))))) = Y at q1 ⊢
    generalize bx V (pot V u ρ m) (pf V N f) N = B at q1 q2
    generalize bx V A (pf V N f) N = B' at q2 ⊢
    generalize bx V A (af V N (mf (mt V u ρ s) f)) N = B'' at q1 ⊢
    generalize su (V * (N + 1)) (fun i => ratR.mul (mf (mt V u ρ s) f i) (mf (mt V u ρ s) f i)) = n3 at q1 q3
    generalize su (V * (N + 1)) (fun i => ratR.mul (f i) (f i)) = n2 at q2 q3 ⊢
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ q1) (to_sub ratR ratO _ _ q2)) (ratO.mul_nonneg _ _ ε0 (to_sub ratR ratO _ _ q3))) ?_
    lib_ring
end

end BoxPiv
#print axioms BoxPiv.pick_t
#print axioms BoxPiv.pick_f
#print axioms BoxPiv.dm_y
#print axioms BoxPiv.dm_t
#print axioms BoxPiv.dm_eq
#print axioms BoxPiv.fin
#print axioms BoxPiv.su_spl
#print axioms BoxPiv.su_blk
#print axioms BoxPiv.su_low
#print axioms BoxPiv.su_le
#print axioms BoxPiv.pf_t
#print axioms BoxPiv.af_t
#print axioms BoxPiv.pf_e
#print axioms BoxPiv.af_e
#print axioms BoxPiv.pf_c
#print axioms BoxPiv.nn_pf
#print axioms BoxPiv.nn_af
#print axioms BoxPiv.bx_ext
#print axioms BoxPiv.bx_le
#print axioms BoxPiv.mt_0
#print axioms BoxPiv.mf_0
#print axioms BoxPiv.mf_mo
#print axioms BoxPiv.mo_af
#print axioms BoxPiv.bk_am
#print axioms BoxPiv.ls_mem
#print axioms BoxPiv.ls_sf
#print axioms BoxPiv.ls_ff
#print axioms BoxPiv.pot_ext
#print axioms BoxPiv.ratio
