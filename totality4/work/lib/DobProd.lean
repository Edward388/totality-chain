/-
  lib/DobProd.lean — T46 shared library: comparison of two product weights on L sites by the one-site differences
  (first half of the Dobrushin contraction, lib/Dobrushin).  All weights are natural numbers.
    Df j s s'    the states s and s' differ at most at the site j
    TV w w' c    w = r + u and w' = r + u' with Σ u = Σ u' ≤ c
    tv_avg       if g changes by at most d then Σ w g ≤ Σ w' g + c d
    Ex w L f     the product weight of w 0, ..., w (L - 1) applied to f
    bB W c d L   Σ_(i < L) c_i d_i W^(L-1), written by recursion;  bB_val  W (bB W c d L) = W^L Σ c_i d_i
    compare      Ex w L f ≤ Ex w' L f + bB W c d L when f changes by at most d_j at the site j
    tele         f s ≤ f s' + Σ_j d_j for any two states of L sites
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KernelMix

namespace LibDobProd
open LibSum LibSemi LibKernelMix

/-- The states differ at most at site j. -/
inductive Df {X : Type} : Nat → List X → List X → Prop
  | here (a b : X) (c : List X) : Df 0 (a :: c) (b :: c)
  | there (a : X) {j : Nat} {c d : List X} : Df j c d → Df (j + 1) (a :: c) (a :: d)

variable {X : Type} (l : List X)

/-- A common part and two remainders of equal mass at most c. -/
def TV (w w' : X → Nat) (c : Nat) : Prop :=
  ∃ (r u u' : X → Nat) (e : Nat), (∀ b, w b = r b + u b) ∧ (∀ b, w' b = r b + u' b) ∧ sum natS u l = e ∧ sum natS u' l = e ∧ e ≤ c

theorem sum_zero_of (u g : X → Nat) : ∀ l : List X, sum natS u l = 0 → sum natS (fun b => u b * g b) l = 0
  | [], _ => rfl
  | a :: l, h => by
    have h' : u a + sum natS u l = 0 := h
    have h1 : u a = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h')) (Nat.zero_le _)
    have h2 : sum natS u l = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h')) (Nat.zero_le _)
    show u a * g a + sum natS (fun b => u b * g b) l = 0
    rw [h1, sum_zero_of u g l h2]; exact (show 0 * g a + 0 = 0 by lib_nat)

/-- Moving a mass e from u to u'. -/
theorem move (u u' g : X → Nat) (d e : Nat) (hg : ∀ b b', g b ≤ g b' + d) (hu : sum natS u l = e) (hu' : sum natS u' l = e) :
    sum natS (fun b => u b * g b) l ≤ sum natS (fun b => u' b * g b) l + e * d := by
  cases e with
  | zero => rw [sum_zero_of u g l hu]; exact Nat.zero_le _
  | succ e =>
    have one : ∀ b, g b * (e + 1) ≤ sum natS (fun b' => u' b' * g b') l + (e + 1) * d := fun b => by
      have h := sum_le (fun b' => u' b' * g b) (fun b' => u' b' * g b' + u' b' * d)
        (fun b' => Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (u' b')) (hg b b')) (Nat.le_of_eq (Nat.left_distrib _ _ _))) l
      have e1 : sum natS (fun b' => u' b' * g b) l = (e + 1) * g b := by
        rw [← hu']; exact (sum_mul natS (g b) u' l).symm
      have e2 : sum natS (fun b' => u' b' * g b' + u' b' * d) l = sum natS (fun b' => u' b' * g b') l + (e + 1) * d := by
        refine (sum_add natS (fun b' => u' b' * g b') (fun b' => u' b' * d) l).trans ?_
        rw [← hu']; exact congrArg (sum natS (fun b' => u' b' * g b') l + ·) (sum_mul natS d u' l).symm
      rw [e1, e2] at h
      exact Nat.le_trans (Nat.le_of_eq (show g b * (e + 1) = (e + 1) * g b by lib_nat)) h
    have tot := sum_le (fun b => u b * (g b * (e + 1))) (fun b => u b * (sum natS (fun b' => u' b' * g b') l + (e + 1) * d))
      (fun b => Nat.mul_le_mul (Nat.le_refl (u b)) (one b)) l
    have e3 : sum natS (fun b => u b * (g b * (e + 1))) l = sum natS (fun b => u b * g b) l * (e + 1) :=
      (sum_ext natS _ _ (fun b => show u b * (g b * (e + 1)) = u b * g b * (e + 1) by lib_nat) l).trans (sum_mul natS (e + 1) _ l).symm
    have e4 : sum natS (fun b => u b * (sum natS (fun b' => u' b' * g b') l + (e + 1) * d)) l
        = (sum natS (fun b' => u' b' * g b') l + (e + 1) * d) * (e + 1) := by
      refine (sum_mul natS _ u l).symm.trans ?_
      rw [hu]
      show (e + 1) * _ = _
      generalize sum natS (fun b' => u' b' * g b') l = a; lib_nat
    rw [e3, e4] at tot
    exact Nat.le_of_mul_le_mul_right tot (Nat.succ_le_succ (Nat.zero_le e))

/-- **One site.** -/
theorem tv_avg (w w' g : X → Nat) (c d : Nat) (h : TV l w w' c) (hg : ∀ b b', g b ≤ g b' + d) :
    sum natS (fun b => w b * g b) l ≤ sum natS (fun b => w' b * g b) l + c * d := by
  obtain ⟨r, u, u', e, h1, h2, h3, h4, h5⟩ := h
  have e1 : ∀ (w u : X → Nat), (∀ b, w b = r b + u b) →
      sum natS (fun b => w b * g b) l = sum natS (fun b => r b * g b) l + sum natS (fun b => u b * g b) l := fun w u h =>
    (sum_ext natS _ (fun b => r b * g b + u b * g b) (fun b => by
      show w b * g b = r b * g b + u b * g b; rw [h b]; generalize r b = x; generalize u b = y; lib_nat) l).trans
      (sum_add natS (fun b => r b * g b) (fun b => u b * g b) l)
  rw [e1 w u h1, e1 w' u' h2]
  refine Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (Nat.le_trans (move l u u' g d e hg h3 h4)
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul h5 (Nat.le_refl d))))) (Nat.le_of_eq ?_)
  generalize sum natS (fun b => r b * g b) l = x; generalize sum natS (fun b => u' b * g b) l = y; lib_nat

/-- The product weight applied to a function. -/
def Ex (w : Nat → X → Nat) : Nat → (List X → Nat) → Nat
  | 0, f => f []
  | L + 1, f => sum natS (fun b => w 0 b * Ex (fun i => w (i + 1)) L (fun c => f (b :: c))) l

theorem Ex_mono (W k : Nat) : ∀ (L : Nat) (w : Nat → X → Nat) (_ : ∀ i, sum natS (w i) l = W) (f h : List X → Nat) (_ : ∀ c, f c ≤ h c + k),
    Ex l w L f ≤ Ex l w L h + W ^ L * k
  | 0, _, _, f, h, e => Nat.le_trans (e []) (Nat.le_of_eq (show h [] + k = h [] + 1 * k by lib_nat))
  | L + 1, w, hw, f, h, e => by
    refine Nat.le_trans (sum_le _ (fun b => w 0 b * Ex l (fun i => w (i + 1)) L (fun c => h (b :: c)) + w 0 b * (W ^ L * k)) (fun b =>
      Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (w 0 b)) (Ex_mono W k L (fun i => w (i + 1)) (fun i => hw (i + 1)) _ _ (fun c => e (b :: c))))
        (Nat.le_of_eq (Nat.left_distrib _ _ _))) l) (Nat.le_of_eq ?_)
    refine (sum_add natS (fun b => w 0 b * Ex l (fun i => w (i + 1)) L (fun c => h (b :: c))) (fun b => w 0 b * (W ^ L * k)) l).trans ?_
    refine congrArg (Ex l w (L + 1) h + ·) ((sum_mul natS (W ^ L * k) (w 0) l).symm.trans ?_)
    rw [hw 0]
    show W * (W ^ L * k) = W ^ L * W * k
    generalize W ^ L = a; lib_nat

/-- The total bound. -/
def bB (W : Nat) : (Nat → Nat) → (Nat → Nat) → Nat → Nat
  | _, _, 0 => 0
  | c, d, L + 1 => c 0 * d 0 * W ^ L + W * bB W (fun i => c (i + 1)) (fun i => d (i + 1)) L

/-- Sum from the front. -/
def sg : (Nat → Nat) → Nat → Nat
  | _, 0 => 0
  | d, L + 1 => d 0 + sg (fun i => d (i + 1)) L

theorem bB_val (W : Nat) : ∀ (L : Nat) (c d : Nat → Nat), W * bB W c d L = W ^ L * sg (fun i => c i * d i) L
  | 0, _, _ => show W * 0 = 1 * 0 by lib_nat
  | L + 1, c, d => by
    show W * (c 0 * d 0 * W ^ L + W * bB W (fun i => c (i + 1)) (fun i => d (i + 1)) L) = W ^ L * W * (c 0 * d 0 + sg (fun i => c (i + 1) * d (i + 1)) L)
    rw [bB_val W L (fun i => c (i + 1)) (fun i => d (i + 1))]
    generalize W ^ L = a; generalize sg (fun i => c (i + 1) * d (i + 1)) L = s; generalize c 0 = x; generalize d 0 = y
    lib_nat

/-- **Comparison of two product weights.** -/
theorem compare (W : Nat) : ∀ (L : Nat) (w w' : Nat → X → Nat) (c d : Nat → Nat) (_ : ∀ i, sum natS (w i) l = W) (_ : ∀ i, sum natS (w' i) l = W)
    (_ : ∀ i, TV l (w i) (w' i) (c i)) (f : List X → Nat) (_ : ∀ j s s', Df j s s' → f s ≤ f s' + d j),
    Ex l w L f ≤ Ex l w' L f + bB W c d L
  | 0, _, _, _, _, _, _, _, _, _ => Nat.le_add_right _ _
  | L + 1, w, w', c, d, hw, hw', ht, f, hf => by
    have s1 := sum_le (fun b => w 0 b * Ex l (fun i => w (i + 1)) L (fun c => f (b :: c)))
      (fun b => w 0 b * Ex l (fun i => w' (i + 1)) L (fun c => f (b :: c)) + w 0 b * bB W (fun i => c (i + 1)) (fun i => d (i + 1)) L) (fun b =>
        Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (w 0 b)) (compare W L (fun i => w (i + 1)) (fun i => w' (i + 1)) (fun i => c (i + 1)) (fun i => d (i + 1))
          (fun i => hw (i + 1)) (fun i => hw' (i + 1)) (fun i => ht (i + 1)) (fun c => f (b :: c)) (fun j s s' h => hf (j + 1) _ _ (.there b h))))
          (Nat.le_of_eq (Nat.left_distrib _ _ _))) l
    have s2 := tv_avg l (w 0) (w' 0) (fun b => Ex l (fun i => w' (i + 1)) L (fun c => f (b :: c))) (c 0) (W ^ L * d 0) (ht 0)
      (fun b b' => Ex_mono l W (d 0) L (fun i => w' (i + 1)) (fun i => hw' (i + 1)) _ _ (fun c => hf 0 _ _ (.here b b' c)))
    refine Nat.le_trans s1 ?_
    rw [show sum natS (fun b => w 0 b * Ex l (fun i => w' (i + 1)) L (fun c => f (b :: c)) + w 0 b * bB W (fun i => c (i + 1)) (fun i => d (i + 1)) L) l
        = sum natS (fun b => w 0 b * Ex l (fun i => w' (i + 1)) L (fun c => f (b :: c))) l + W * bB W (fun i => c (i + 1)) (fun i => d (i + 1)) L from
      (sum_add natS _ _ l).trans (congrArg (sum natS (fun b => w 0 b * Ex l (fun i => w' (i + 1)) L (fun c => f (b :: c))) l + ·)
        ((sum_mul natS _ (w 0) l).symm.trans (congrArg (· * bB W (fun i => c (i + 1)) (fun i => d (i + 1)) L) (hw 0))))]
    refine Nat.le_trans (Nat.add_le_add s2 (Nat.le_refl _)) (Nat.le_of_eq ?_)
    show Ex l w' (L + 1) f + c 0 * (W ^ L * d 0) + W * bB W (fun i => c (i + 1)) (fun i => d (i + 1)) L
      = Ex l w' (L + 1) f + (c 0 * d 0 * W ^ L + W * bB W (fun i => c (i + 1)) (fun i => d (i + 1)) L)
    generalize Ex l w' (L + 1) f = a; generalize W * bB W (fun i => c (i + 1)) (fun i => d (i + 1)) L = b; generalize W ^ L = p
    generalize c 0 = x; generalize d 0 = y
    lib_nat

/-- **Any two states.** -/
theorem tele : ∀ (s s' : List X) (f : List X → Nat) (d : Nat → Nat) (_ : s.length = s'.length) (_ : ∀ j s s', Df j s s' → f s ≤ f s' + d j),
    f s ≤ f s' + sg d s.length
  | [], [], _, _, _, _ => Nat.le_add_right _ _
  | [], _ :: _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, h, _ => nomatch h
  | a :: s, b :: s', f, d, h, hf =>
    Nat.le_trans (hf 0 _ _ (.here a b s)) (Nat.le_trans (Nat.add_le_add (tele s s' (fun c => f (b :: c)) (fun i => d (i + 1)) (Nat.succ.inj h)
      (fun j _ _ h => hf (j + 1) _ _ (.there b h))) (Nat.le_refl _)) (Nat.le_of_eq (by
        show f (b :: s') + sg (fun i => d (i + 1)) s.length + d 0 = f (b :: s') + (d 0 + sg (fun i => d (i + 1)) s.length)
        generalize f (b :: s') = x; generalize sg (fun i => d (i + 1)) s.length = y; generalize d 0 = z; lib_nat)))

end LibDobProd

#print axioms LibDobProd.sum_zero_of
#print axioms LibDobProd.move
#print axioms LibDobProd.tv_avg
#print axioms LibDobProd.Ex_mono
#print axioms LibDobProd.bB_val
#print axioms LibDobProd.compare
#print axioms LibDobProd.tele
