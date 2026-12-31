/-
  lib/E4Minors.lean — T46 shared library, cycle 655 (G463a): first-row splitting of principal 4×4 minors.

    m4 B r s u v      principal minor on rows/columns r, s, u, v (d4)
    m4_split          m4(0, s+1, u+1, v+1) = B₀₀ m3(N; s, u, v) − b_s q(s,u,v) − b_u q(u,s,v) − b_v q(v,s,u)
                      (N = sh B, b_x = B₀,ₓ₊₁, q = E4Rec.q)
  Lean 4 core only, no axioms.
-/
import lib.Newton5x5

namespace LibE4Minors
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibE4Rec LibPermRows LibPermRows4 LibE3Minors

variable {R : Type} (K : CRing R)

def m4 (B : Nat → Nat → R) (r s u v : Nat) : R :=
  d4 K (fun c => B r c) (fun c => B s c) (fun c => B u c) (fun c => B v c) r s u v

theorem m4_split (B : Nat → Nat → R) (s u v : Nat) :
    m4 K B 0 (s + 1) (u + 1) (v + 1)
      = K.add (K.add (K.add (K.mul (B 0 0) (m3 K (sh B) s u v)) (K.neg (K.mul (B 0 (s + 1)) (q K B s u v))))
          (K.neg (K.mul (B 0 (u + 1)) (q K B u s v)))) (K.neg (K.mul (B 0 (v + 1)) (q K B v s u))) := by
  unfold m4 d4 m3 q d3 sh; dsimp only; lib_ring

def W (B : Nat → Nat → R) (t r s : Nat) : R := K.mul (B 0 (t + 1)) (q K B t r s)

theorem q_eq1 (B : Nat → Nat → R) (t s : Nat) : q K B t t s = K.zero := by unfold q d3; dsimp only; lib_ring
theorem q_eq2 (B : Nat → Nat → R) (t r : Nat) : q K B t r t = K.zero := by unfold q d3; dsimp only; lib_ring

theorem perm_outer (f : Nat → Nat → Nat → R) (l : List Nat) :
    sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun c => f a b c) l) l) l
      = sum (toSemi K) (fun b => sum (toSemi K) (fun a => sum (toSemi K) (fun c => f a b c) l) l) l :=
  sum_swap (toSemi K) _ _ _
theorem perm_inner (f : Nat → Nat → Nat → R) (l : List Nat) :
    sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun c => f a b c) l) l) l
      = sum (toSemi K) (fun a => sum (toSemi K) (fun c => sum (toSemi K) (fun b => f a b c) l) l) l :=
  sum_ext (toSemi K) _ _ (fun a => sum_swap (toSemi K) _ _ _) _

theorem sum3_add (f g h : Nat → Nat → Nat → R) (l : List Nat) :
    sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun c => K.add (K.add (f a b c) (g a b c)) (h a b c)) l) l) l
      = K.add (K.add (sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun c => f a b c) l) l) l)
          (sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun c => g a b c) l) l) l))
          (sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun c => h a b c) l) l) l) := by
  have e2 : ∀ (F G : Nat → Nat → Nat → R), sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun c => K.add (F a b c) (G a b c)) l) l) l
      = K.add (sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun c => F a b c) l) l) l)
          (sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun c => G a b c) l) l) l) := by
    intro F G
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun a => Eq.trans (sum_ext (toSemi K) _ _ (fun b => LibSum.sum_add (toSemi K) _ _ _) _) (LibSum.sum_add (toSemi K) _ _ _)) _) ?_
    exact LibSum.sum_add (toSemi K) _ _ _
  rw [e2 (fun a b c => K.add (f a b c) (g a b c)) h, e2 f g]

/-- **Triple rearrangement: Σ_{s<u<v} (W(s,u,v) + W(u,s,v) + W(v,s,u)) = Σ_t Σ_{r<s} W(t, r, s).** -/
theorem reindex3 (n : Nat) (B : Nat → Nat → R) :
    sum (toSemi K) (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v => K.mul (LibD3Rows.I K s u) (K.mul (LibD3Rows.I K u v)
      (K.add (K.add (W K B s u v) (W K B u s v)) (W K B v s u)))) (rng n)) (rng n)) (rng n)
      = sum (toSemi K) (fun t => sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (LibD3Rows.I K r s) (W K B t r s)) (rng n)) (rng n)) (rng n) := by
  -- pointwise split of the right side
  have hpt : ∀ t r s, K.mul (LibD3Rows.I K r s) (W K B t r s)
      = K.add (K.add (K.mul (LibD3Rows.I K t r) (K.mul (LibD3Rows.I K r s) (W K B t r s)))
          (K.mul (LibD3Rows.I K r t) (K.mul (LibD3Rows.I K t s) (W K B t r s))))
          (K.mul (LibD3Rows.I K r s) (K.mul (LibD3Rows.I K s t) (W K B t r s))) := by
    intro t r s
    cases Nat.lt_or_ge r s with
    | inr h =>
      rw [LibE5Rec.I_ge K r s h]
      cases Nat.lt_or_ge r t with
      | inl h1 =>
        have h2 : s ≤ t := Nat.le_of_not_lt (fun h2 => Nat.not_lt_of_le h (Nat.lt_trans h1 h2))
        rw [LibE5Rec.I_ge K t s h2]; generalize LibD3Rows.I K t r = x; generalize LibD3Rows.I K r t = y; generalize LibD3Rows.I K s t = z; generalize W K B t r s = w; lib_ring
      | inr h1 => rw [LibE5Rec.I_ge K r t h1]; generalize LibD3Rows.I K t r = x; generalize LibD3Rows.I K t s = y; generalize LibD3Rows.I K s t = z; generalize W K B t r s = w; lib_ring
    | inl hrs =>
      rw [LibE5Rec.I_lt K r s hrs]
      cases Nat.lt_or_ge t r with
      | inl h =>
        rw [LibE5Rec.I_lt K t r h, LibE5Rec.I_ge K r t (Nat.le_of_lt h), LibE5Rec.I_ge K s t (Nat.le_of_lt (Nat.lt_trans h hrs))]
        generalize LibD3Rows.I K t s = y; generalize W K B t r s = w; lib_ring
      | inr h =>
        cases Nat.decEq t r with
        | isTrue e => subst e; unfold W; rw [q_eq1]; generalize LibD3Rows.I K t t = a; generalize LibD3Rows.I K t s = b; generalize LibD3Rows.I K s t = c; generalize B 0 (t + 1) = x; lib_ring
        | isFalse e =>
          have hrt : r < t := Nat.lt_of_le_of_ne h (fun e' => e e'.symm)
          rw [LibE5Rec.I_ge K t r h, LibE5Rec.I_lt K r t hrt]
          cases Nat.lt_or_ge t s with
          | inl h2 => rw [LibE5Rec.I_lt K t s h2, LibE5Rec.I_ge K s t (Nat.le_of_lt h2)]; generalize W K B t r s = w; lib_ring
          | inr h2 =>
            cases Nat.decEq t s with
            | isTrue e2 => subst e2; unfold W; rw [q_eq2]; generalize LibD3Rows.I K t t = a; generalize B 0 (t + 1) = x; lib_ring
            | isFalse e2 =>
              have hst : s < t := Nat.lt_of_le_of_ne h2 (fun e' => e2 e'.symm)
              rw [LibE5Rec.I_ge K t s h2, LibE5Rec.I_lt K s t hst]; generalize W K B t r s = w; lib_ring
  rw [sum_ext (toSemi K) _ _ (fun t => sum_ext (toSemi K) _ _ (fun r => sum_ext (toSemi K) _ _ (fun s => hpt t r s) _) _) _, sum3_add]
  -- left side also into three chunks
  have hl : ∀ s u v, K.mul (LibD3Rows.I K s u) (K.mul (LibD3Rows.I K u v) (K.add (K.add (W K B s u v) (W K B u s v)) (W K B v s u)))
      = K.add (K.add (K.mul (LibD3Rows.I K s u) (K.mul (LibD3Rows.I K u v) (W K B s u v))) (K.mul (LibD3Rows.I K s u) (K.mul (LibD3Rows.I K u v) (W K B u s v))))
          (K.mul (LibD3Rows.I K s u) (K.mul (LibD3Rows.I K u v) (W K B v s u))) := by
    intro s u v; generalize LibD3Rows.I K s u = a; generalize LibD3Rows.I K u v = b
    generalize W K B s u v = x; generalize W K B u s v = y; generalize W K B v s u = z; lib_ring
  rw [sum_ext (toSemi K) _ _ (fun s => sum_ext (toSemi K) _ _ (fun u => sum_ext (toSemi K) _ _ (fun v => hl s u v) _) _) _, sum3_add]
  refine congr (congrArg K.add (congr (congrArg K.add rfl) ?_)) ?_
  · -- (s,u,v) = (r,t,s): swap the two outer indices
    rw [perm_outer K (fun t r s => K.mul (LibD3Rows.I K r t) (K.mul (LibD3Rows.I K t s) (W K B t r s)))]
  · rw [perm_outer K (fun t r s => K.mul (LibD3Rows.I K r s) (K.mul (LibD3Rows.I K s t) (W K B t r s))),
      perm_inner K (fun r t s => K.mul (LibD3Rows.I K r s) (K.mul (LibD3Rows.I K s t) (W K B t r s)))]

open LibD3Rows in
def S4m (n : Nat) (B : Nat → Nat → R) : R :=
  sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v =>
    K.mul (I K r s) (K.mul (I K s u) (K.mul (I K u v) (m4 K B r s u v)))) (rng n)) (rng n)) (rng n)) (rng n)

open LibD3Rows in
theorem e4_minors : ∀ (n : Nat) (B : Nat → Nat → R), e4 K n B = S4m K n B
  | 0, _ => rfl
  | n + 1, B => by
    show K.add (K.add (e4 K n (sh B)) (K.mul (B 0 0) (LibE3Rec.e3 K n (sh B)))) (K.neg (sum (toSemi K) (fun t => K.mul (B 0 (t + 1)) (Q3 K B n t)) (rng n)))
      = S4m K (n + 1) B
    have hQ : sum (toSemi K) (fun t => K.mul (B 0 (t + 1)) (Q3 K B n t)) (rng n)
        = sum (toSemi K) (fun t => sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (I K r s) (W K B t r s)) (rng n)) (rng n)) (rng n) := by
      apply sum_ext (toSemi K); intro t
      unfold Q3
      refine Eq.trans (mul_sum (toSemi K) _ _ _) (sum_ext (toSemi K) _ _ (fun r => ?_) _)
      refine Eq.trans (mul_sum (toSemi K) _ _ _) (sum_ext (toSemi K) _ _ (fun s => ?_) _)
      unfold W I
      show K.mul (B 0 (t + 1)) (K.mul (indK (toSemi K) (decide (r < s))) (q K B t r s)) = _
      generalize indK (toSemi K) (decide (r < s)) = d; generalize q K B t r s = x; generalize B 0 (t + 1) = b; lib_ring
    rw [e4_minors n (sh B), e3_minors K n (sh B), hQ, ← reindex3]
    unfold S4m S3m
    rw [LibDetKernel.sum_split0 K n]
    have hr0 : sum (toSemi K) (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v => K.mul (I K 0 s) (K.mul (I K s u) (K.mul (I K u v) (m4 K B 0 s u v)))) (rng (n + 1))) (rng (n + 1))) (rng (n + 1))
        = sum (toSemi K) (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v => K.mul (I K s u) (K.mul (I K u v) (m4 K B 0 (s + 1) (u + 1) (v + 1)))) (rng n)) (rng n)) (rng n) := by
      rw [split_drop K n _ (by
        refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun u => ?_) _) (sum_zero (toSemi K) _)
        refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun v => by show K.mul (I K 0 0) _ = K.zero; rw [I_zero]; exact DetChain.zero_mul' K _) _) (sum_zero (toSemi K) _))]
      apply sum_ext (toSemi K); intro s
      rw [split_drop K n _ (by
        refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun v => by
          show K.mul (I K 0 (s + 1)) (K.mul (I K (s + 1) 0) _) = K.zero; rw [I_zero]
          generalize I K 0 (s + 1) = a; generalize K.mul (I K 0 v) (m4 K B 0 (s + 1) 0 v) = d; show K.mul a (K.mul K.zero d) = K.zero; lib_ring) _) (sum_zero (toSemi K) _))]
      apply sum_ext (toSemi K); intro u
      rw [split_drop K n _ (by
        show K.mul (I K 0 (s + 1)) (K.mul (I K (s + 1) (u + 1)) (K.mul (I K (u + 1) 0) _)) = K.zero; rw [I_zero]
        generalize I K 0 (s + 1) = a; generalize I K (s + 1) (u + 1) = b; generalize m4 K B 0 (s + 1) (u + 1) 0 = d; show K.mul a (K.mul b (K.mul K.zero d)) = K.zero; lib_ring)]
      apply sum_ext (toSemi K); intro v
      rw [I_0s, I_succ, I_succ]
      show K.mul K.one _ = _; exact K.one_mul _
    have hr1 : sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v => K.mul (I K (r + 1) s) (K.mul (I K s u) (K.mul (I K u v) (m4 K B (r + 1) s u v)))) (rng (n + 1))) (rng (n + 1))) (rng (n + 1))) (rng n)
        = sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v => K.mul (I K r s) (K.mul (I K s u) (K.mul (I K u v) (m4 K (sh B) r s u v)))) (rng n)) (rng n)) (rng n)) (rng n) := by
      apply sum_ext (toSemi K); intro r
      rw [split_drop K n _ (by
        refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun u => ?_) _) (sum_zero (toSemi K) _)
        refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun v => by show K.mul (I K (r + 1) 0) _ = K.zero; rw [I_zero]; exact DetChain.zero_mul' K _) _) (sum_zero (toSemi K) _))]
      apply sum_ext (toSemi K); intro s
      rw [split_drop K n _ (by
        refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun v => by
          show K.mul (I K (r + 1) (s + 1)) (K.mul (I K (s + 1) 0) _) = K.zero; rw [I_zero]
          generalize I K (r + 1) (s + 1) = a; generalize K.mul (I K 0 v) (m4 K B (r + 1) (s + 1) 0 v) = d; show K.mul a (K.mul K.zero d) = K.zero; lib_ring) _) (sum_zero (toSemi K) _))]
      apply sum_ext (toSemi K); intro u
      rw [split_drop K n _ (by
        show K.mul (I K (r + 1) (s + 1)) (K.mul (I K (s + 1) (u + 1)) (K.mul (I K (u + 1) 0) _)) = K.zero; rw [I_zero]
        generalize I K (r + 1) (s + 1) = a; generalize I K (s + 1) (u + 1) = b; generalize m4 K B (r + 1) (s + 1) (u + 1) 0 = d; show K.mul a (K.mul b (K.mul K.zero d)) = K.zero; lib_ring)]
      apply sum_ext (toSemi K); intro v
      rw [I_succ, I_succ, I_succ]; rfl
    rw [hr0, hr1]
    have hm : sum (toSemi K) (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v => K.mul (I K s u) (K.mul (I K u v) (m4 K B 0 (s + 1) (u + 1) (v + 1)))) (rng n)) (rng n)) (rng n)
        = K.add (K.mul (B 0 0) (sum (toSemi K) (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v => K.mul (I K s u) (K.mul (I K u v) (m3 K (sh B) s u v))) (rng n)) (rng n)) (rng n)))
            (K.neg (sum (toSemi K) (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v => K.mul (I K s u) (K.mul (I K u v)
              (K.add (K.add (W K B s u v) (W K B u s v)) (W K B v s u)))) (rng n)) (rng n)) (rng n))) := by
      refine Eq.trans (sum_ext (toSemi K) _ (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v => K.add (K.mul (B 0 0) (K.mul (I K s u) (K.mul (I K u v) (m3 K (sh B) s u v))))
          (K.neg (K.mul (I K s u) (K.mul (I K u v) (K.add (K.add (W K B s u v) (W K B u s v)) (W K B v s u)))))) (rng n)) (rng n)) (fun s =>
        sum_ext (toSemi K) _ _ (fun u => sum_ext (toSemi K) _ _ (fun v => by
          rw [m4_split]; unfold W
          generalize I K s u = a; generalize I K u v = b; generalize m3 K (sh B) s u v = x
          generalize q K B s u v = q1; generalize q K B u s v = q2; generalize q K B v s u = q3
          generalize B 0 0 = a0; generalize B 0 (s + 1) = b1; generalize B 0 (u + 1) = b2; generalize B 0 (v + 1) = b3; lib_ring) _) _) _) ?_
      refine Eq.trans (sum_ext (toSemi K) _ _ (fun s => Eq.trans (sum_ext (toSemi K) _ _ (fun u => (LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add rfl) (LibSum.sum_neg K _ _))) _)
        ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add rfl) (LibSum.sum_neg K _ _)))) _) ?_
      refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
      rw [LibSum.sum_neg K]
      refine congr (congrArg K.add ?_) rfl
      refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
      apply sum_ext (toSemi K); intro s
      refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
      apply sum_ext (toSemi K); intro u
      exact (mul_sum (toSemi K) _ _ _).symm
    rw [hm]
    generalize sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v => K.mul (I K r s) (K.mul (I K s u) (K.mul (I K u v) (m4 K (sh B) r s u v)))) (rng n)) (rng n)) (rng n)) (rng n) = X
    generalize sum (toSemi K) (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v => K.mul (I K s u) (K.mul (I K u v) (m3 K (sh B) s u v))) (rng n)) (rng n)) (rng n) = Y
    generalize sum (toSemi K) (fun s => sum (toSemi K) (fun u => sum (toSemi K) (fun v => K.mul (I K s u) (K.mul (I K u v)
              (K.add (K.add (W K B s u v) (W K B u s v)) (W K B v s u)))) (rng n)) (rng n)) (rng n) = Z
    generalize B 0 0 = a
    show _ = K.add (K.add (K.mul a Y) (K.neg Z)) X
    lib_ring

end LibE4Minors

#print axioms LibE4Minors.m4_split
#print axioms LibE4Minors.reindex3
#print axioms LibE4Minors.e4_minors

#print axioms LibE4Minors.q_eq1
#print axioms LibE4Minors.q_eq2
#print axioms LibE4Minors.perm_outer
#print axioms LibE4Minors.perm_inner
#print axioms LibE4Minors.sum3_add
