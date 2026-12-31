/-
  lib/E5Minors.lean — T46 shared library, cycle 657 (G465a): principal 5×5 minors and first-row splitting.

    d5           Laplace expansion along the last row (via d4)
    m5 B r s u v w   principal minor on rows/columns r, s, u, v, w
    e5_minors    e5 = Σ_{r<s<u<v<w} principal 5×5 minors (any n);  e5_tp, c_tp5  transpose invariance
    m5_split     m5(0, s+1, u+1, v+1, w+1) = B₀₀ m4(N) − b_s q4(s,u,v,w) − b_u q4(u,s,v,w) − b_v q4(v,s,u,w) − b_w q4(w,s,u,v)
  Lean 4 core only, no axioms.
-/
import lib.E4Tp

namespace LibE5Minors
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibPermRows LibPermRows4 LibE4Minors LibE5Rec

variable {R : Type} (K : CRing R)

def d5 (u v w z y : Nat → R) (p1 p2 p3 p4 p5 : Nat) : R :=
  K.add (K.add (K.add (K.add (K.mul (y p5) (d4 K u v w z p1 p2 p3 p4)) (K.neg (K.mul (y p4) (d4 K u v w z p1 p2 p3 p5))))
    (K.mul (y p3) (d4 K u v w z p1 p2 p4 p5))) (K.neg (K.mul (y p2) (d4 K u v w z p1 p3 p4 p5)))) (K.mul (y p1) (d4 K u v w z p2 p3 p4 p5))

def m5 (B : Nat → Nat → R) (r s u v w : Nat) : R :=
  d5 K (fun c => B r c) (fun c => B s c) (fun c => B u c) (fun c => B v c) (fun c => B w c) r s u v w

theorem m5_split (B : Nat → Nat → R) (s u v w : Nat) :
    m5 K B 0 (s + 1) (u + 1) (v + 1) (w + 1)
      = K.add (K.add (K.add (K.add (K.mul (B 0 0) (m4 K (sh B) s u v w)) (K.neg (K.mul (B 0 (s + 1)) (q4 K B s u v w))))
          (K.neg (K.mul (B 0 (u + 1)) (q4 K B u s v w)))) (K.neg (K.mul (B 0 (v + 1)) (q4 K B v s u w))))
          (K.neg (K.mul (B 0 (w + 1)) (q4 K B w s u v))) := by
  unfold m5 d5 m4 q4 d4 d3 sh; dsimp only; lib_ring

open LibD3Rows in
def W4 (B : Nat → Nat → R) (t r s u : Nat) : R := K.mul (B 0 (t + 1)) (q4 K B t r s u)

theorem q4_eq1 (B : Nat → Nat → R) (t s u : Nat) : q4 K B t t s u = K.zero := by unfold q4 d4 d3; dsimp only; lib_ring
theorem q4_eq2 (B : Nat → Nat → R) (t r u : Nat) : q4 K B t r t u = K.zero := by unfold q4 d4 d3; dsimp only; lib_ring
theorem q4_eq3 (B : Nat → Nat → R) (t r s : Nat) : q4 K B t r s t = K.zero := by unfold q4 d4 d3; dsimp only; lib_ring

open LibD3Rows in
/-- Split by the position of t (r < s < u fixed). -/
theorem part4 (B : Nat → Nat → R) (t r s u : Nat) (hrs : r < s) (hsu : s < u) :
    W4 K B t r s u = K.add (K.add (K.add (K.mul (I K t r) (W4 K B t r s u)) (K.mul (K.mul (I K r t) (I K t s)) (W4 K B t r s u)))
      (K.mul (K.mul (I K s t) (I K t u)) (W4 K B t r s u))) (K.mul (I K u t) (W4 K B t r s u)) := by
  have hru := Nat.lt_trans hrs hsu
  cases Nat.lt_or_ge t r with
  | inl h =>
    rw [LibE5Rec.I_lt K t r h, LibE5Rec.I_ge K r t (Nat.le_of_lt h), LibE5Rec.I_ge K s t (Nat.le_of_lt (Nat.lt_trans h hrs)),
      LibE5Rec.I_ge K u t (Nat.le_of_lt (Nat.lt_trans h hru))]
    generalize I K t s = x; generalize I K t u = y; generalize W4 K B t r s u = w; lib_ring
  | inr h =>
    cases Nat.decEq t r with
    | isTrue e => subst e; unfold W4; rw [q4_eq1]; generalize B 0 (t + 1) = b; generalize I K t t = a1; generalize I K t s = a2; generalize I K s t = a3; generalize I K t u = a4; generalize I K u t = a5; lib_ring
    | isFalse e =>
      have hrt : r < t := Nat.lt_of_le_of_ne h (fun e' => e e'.symm)
      rw [LibE5Rec.I_ge K t r h, LibE5Rec.I_lt K r t hrt]
      cases Nat.lt_or_ge t s with
      | inl h2 =>
        rw [LibE5Rec.I_lt K t s h2, LibE5Rec.I_ge K s t (Nat.le_of_lt h2), LibE5Rec.I_ge K u t (Nat.le_of_lt (Nat.lt_trans h2 hsu))]
        generalize I K t u = y; generalize W4 K B t r s u = w; lib_ring
      | inr h2 =>
        rw [LibE5Rec.I_ge K t s h2]
        cases Nat.decEq t s with
        | isTrue e2 => subst e2; unfold W4; rw [q4_eq2]; generalize B 0 (t + 1) = b; generalize I K t t = a3; generalize I K t u = a4; generalize I K u t = a5; lib_ring
        | isFalse e2 =>
          have hst : s < t := Nat.lt_of_le_of_ne h2 (fun e' => e2 e'.symm)
          rw [LibE5Rec.I_lt K s t hst]
          cases Nat.lt_or_ge t u with
          | inl h3 => rw [LibE5Rec.I_lt K t u h3, LibE5Rec.I_ge K u t (Nat.le_of_lt h3)]; generalize W4 K B t r s u = w; lib_ring
          | inr h3 =>
            rw [LibE5Rec.I_ge K t u h3]
            cases Nat.decEq t u with
            | isTrue e3 => subst e3; unfold W4; rw [q4_eq3]; generalize B 0 (t + 1) = b; generalize I K t t = a5; lib_ring
            | isFalse e3 =>
              have hut : u < t := Nat.lt_of_le_of_ne h3 (fun e' => e3 e'.symm)
              rw [LibE5Rec.I_lt K u t hut]; generalize W4 K B t r s u = w; lib_ring

open LibD3Rows in
theorem I_chain (a b c : Nat) : K.mul (K.mul (I K a b) (I K b c)) (I K a c) = K.mul (I K a b) (I K b c) := by
  cases Nat.lt_or_ge a b with
  | inl h1 =>
    cases Nat.lt_or_ge b c with
    | inl h2 => rw [LibE5Rec.I_lt K a b h1, LibE5Rec.I_lt K b c h2, LibE5Rec.I_lt K a c (Nat.lt_trans h1 h2)]; lib_ring
    | inr h2 => rw [LibE5Rec.I_ge K b c h2]; generalize I K a b = x; generalize I K a c = y; lib_ring
  | inr h1 => rw [LibE5Rec.I_ge K a b h1]; generalize I K b c = x; generalize I K a c = y; lib_ring

abbrev S4 (f : Nat → Nat → Nat → Nat → R) (l : List Nat) : R :=
  sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun c => sum (toSemi K) (fun d => f a b c d) l) l) l) l

theorem S4_ext (f g : Nat → Nat → Nat → Nat → R) (l : List Nat) (h : ∀ a b c d, f a b c d = g a b c d) : S4 K f l = S4 K g l :=
  sum_ext (toSemi K) _ _ (fun a => sum_ext (toSemi K) _ _ (fun b => sum_ext (toSemi K) _ _ (fun c => sum_ext (toSemi K) _ _ (fun d => h a b c d) _) _) _) _

theorem S4_add (f g : Nat → Nat → Nat → Nat → R) (l : List Nat) :
    S4 K (fun a b c d => K.add (f a b c d) (g a b c d)) l = K.add (S4 K f l) (S4 K g l) := by
  unfold S4
  refine Eq.trans (sum_ext (toSemi K) _ _ (fun a => Eq.trans (sum_ext (toSemi K) _ _ (fun b =>
    Eq.trans (sum_ext (toSemi K) _ _ (fun c => LibSum.sum_add (toSemi K) _ _ _) _) (LibSum.sum_add (toSemi K) _ _ _)) _) (LibSum.sum_add (toSemi K) _ _ _)) _) ?_
  exact LibSum.sum_add (toSemi K) _ _ _

theorem S4_sw12 (f : Nat → Nat → Nat → Nat → R) (l : List Nat) : S4 K f l = S4 K (fun b a c d => f a b c d) l :=
  sum_swap (toSemi K) _ _ _
theorem S4_sw23 (f : Nat → Nat → Nat → Nat → R) (l : List Nat) : S4 K f l = S4 K (fun a c b d => f a b c d) l :=
  sum_ext (toSemi K) _ _ (fun a => sum_swap (toSemi K) _ _ _) _
theorem S4_sw34 (f : Nat → Nat → Nat → Nat → R) (l : List Nat) : S4 K f l = S4 K (fun a b d c => f a b c d) l :=
  sum_ext (toSemi K) _ _ (fun a => sum_ext (toSemi K) _ _ (fun b => sum_swap (toSemi K) _ _ _) _) _

open LibD3Rows in
/-- **Rearrangement of four indices.** -/
theorem reindex4 (n : Nat) (B : Nat → Nat → R) :
    S4 K (fun a b c d => K.mul (I K a b) (K.mul (I K b c) (K.mul (I K c d)
      (K.add (K.add (K.add (W4 K B a b c d) (W4 K B b a c d)) (W4 K B c a b d)) (W4 K B d a b c))))) (rng n)
      = S4 K (fun t r s u => K.mul (I K r s) (K.mul (I K s u) (W4 K B t r s u))) (rng n) := by
  -- right side into four chunks
  have hR : S4 K (fun t r s u => K.mul (I K r s) (K.mul (I K s u) (W4 K B t r s u))) (rng n)
      = S4 K (fun t r s u => K.add (K.add (K.add (K.mul (I K t r) (K.mul (I K r s) (K.mul (I K s u) (W4 K B t r s u))))
          (K.mul (I K r t) (K.mul (I K t s) (K.mul (I K s u) (W4 K B t r s u)))))
          (K.mul (I K r s) (K.mul (I K s t) (K.mul (I K t u) (W4 K B t r s u)))))
          (K.mul (I K r s) (K.mul (I K s u) (K.mul (I K u t) (W4 K B t r s u))))) (rng n) := by
    apply S4_ext; intro t r s u
    cases Nat.lt_or_ge r s with
    | inr h =>
      rw [LibE5Rec.I_ge K r s h]
      cases Nat.lt_or_ge r t with
      | inl h1 =>
        rw [LibE5Rec.I_ge K t s (Nat.le_of_not_lt (fun h2 => Nat.not_lt_of_le h (Nat.lt_trans h1 h2)))]
        generalize I K t r = x1; generalize I K r t = x2; generalize I K s u = x3; generalize I K s t = x4; generalize I K t u = x5; generalize I K u t = x6; generalize W4 K B t r s u = w; lib_ring
      | inr h1 =>
        rw [LibE5Rec.I_ge K r t h1]
        generalize I K t r = x1; generalize I K t s = x2; generalize I K s u = x3; generalize I K s t = x4; generalize I K t u = x5; generalize I K u t = x6; generalize W4 K B t r s u = w; lib_ring
    | inl hrs =>
      cases Nat.lt_or_ge s u with
      | inr h =>
        rw [LibE5Rec.I_ge K s u h]
        cases Nat.lt_or_ge s t with
        | inl h1 =>
          rw [LibE5Rec.I_ge K t u (Nat.le_of_not_lt (fun h2 => Nat.not_lt_of_le h (Nat.lt_trans h1 h2)))]
          generalize I K t r = x1; generalize I K r t = x2; generalize I K r s = x3; generalize I K t s = x4; generalize I K s t = x5; generalize I K u t = x6; generalize W4 K B t r s u = w; lib_ring
        | inr h1 =>
          rw [LibE5Rec.I_ge K s t h1]
          generalize I K t r = x1; generalize I K r t = x2; generalize I K r s = x3; generalize I K t s = x4; generalize I K t u = x5; generalize I K u t = x6; generalize W4 K B t r s u = w; lib_ring
      | inl hsu =>
        refine Eq.trans (congrArg (K.mul (I K r s)) (congrArg (K.mul (I K s u)) (part4 K B t r s u hrs hsu))) ?_
        rw [LibE5Rec.I_lt K r s hrs, LibE5Rec.I_lt K s u hsu]
        generalize I K t r = x1; generalize I K r t = x2; generalize I K t s = x3; generalize I K s t = x4; generalize I K t u = x5; generalize I K u t = x6; generalize W4 K B t r s u = w; lib_ring
  rw [hR, S4_add, S4_add, S4_add]
  -- left side also into four chunks
  rw [S4_ext K _ (fun a b c d => K.add (K.add (K.add (K.mul (I K a b) (K.mul (I K b c) (K.mul (I K c d) (W4 K B a b c d))))
      (K.mul (I K a b) (K.mul (I K b c) (K.mul (I K c d) (W4 K B b a c d)))))
      (K.mul (I K a b) (K.mul (I K b c) (K.mul (I K c d) (W4 K B c a b d)))))
      (K.mul (I K a b) (K.mul (I K b c) (K.mul (I K c d) (W4 K B d a b c))))) _ (fun a b c d => by
      generalize I K a b = x; generalize I K b c = y; generalize I K c d = z
      generalize W4 K B a b c d = w1; generalize W4 K B b a c d = w2; generalize W4 K B c a b d = w3; generalize W4 K B d a b c = w4; lib_ring),
    S4_add, S4_add, S4_add]
  refine congr (congrArg K.add (congr (congrArg K.add (congr (congrArg K.add ?_) ?_)) ?_)) ?_
  · apply S4_ext; intro t r s u
    generalize I K t r = x; generalize I K r s = y; generalize I K s u = z; generalize W4 K B t r s u = w; lib_ring
  · rw [S4_sw12 K (fun t r s u => K.mul (I K r t) (K.mul (I K t s) (K.mul (I K s u) (W4 K B t r s u))))]
  · rw [S4_sw12 K (fun t r s u => K.mul (I K r s) (K.mul (I K s t) (K.mul (I K t u) (W4 K B t r s u)))),
      S4_sw23 K (fun r t s u => K.mul (I K r s) (K.mul (I K s t) (K.mul (I K t u) (W4 K B t r s u))))]
  · rw [S4_sw12 K (fun t r s u => K.mul (I K r s) (K.mul (I K s u) (K.mul (I K u t) (W4 K B t r s u)))),
      S4_sw23 K (fun r t s u => K.mul (I K r s) (K.mul (I K s u) (K.mul (I K u t) (W4 K B t r s u)))),
      S4_sw34 K (fun r s t u => K.mul (I K r s) (K.mul (I K s u) (K.mul (I K u t) (W4 K B t r s u))))]

open LibD3Rows in
def S5m (n : Nat) (B : Nat → Nat → R) : R :=
  sum (toSemi K) (fun r => S4 K (fun s u v w => K.mul (I K r s) (K.mul (I K s u) (K.mul (I K u v) (K.mul (I K v w) (m5 K B r s u v w))))) (rng n)) (rng n)

open LibD3Rows in
theorem drop0 (n : Nat) (f : Nat → R) (h : f 0 = K.zero) : sum (toSemi K) f (rng (n + 1)) = sum (toSemi K) (fun k => f (k + 1)) (rng n) :=
  split_drop K n f h

open LibD3Rows in
theorem e5_minors : ∀ (n : Nat) (B : Nat → Nat → R), e5 K n B = S5m K n B
  | 0, _ => rfl
  | n + 1, B => by
    show K.add (K.add (e5 K n (sh B)) (K.mul (B 0 0) (LibE4Rec.e4 K n (sh B)))) (K.neg (sum (toSemi K) (fun t => K.mul (B 0 (t + 1)) (Q4 K B n t)) (rng n)))
      = S5m K (n + 1) B
    have hQ : sum (toSemi K) (fun t => K.mul (B 0 (t + 1)) (Q4 K B n t)) (rng n)
        = S4 K (fun t r s u => K.mul (I K r s) (K.mul (I K s u) (W4 K B t r s u))) (rng n) := by
      apply sum_ext (toSemi K); intro t
      unfold Q4
      refine Eq.trans (mul_sum (toSemi K) _ _ _) (sum_ext (toSemi K) _ _ (fun r => ?_) _)
      refine Eq.trans (mul_sum (toSemi K) _ _ _) (sum_ext (toSemi K) _ _ (fun s => ?_) _)
      refine Eq.trans (mul_sum (toSemi K) _ _ _) (sum_ext (toSemi K) _ _ (fun u => ?_) _)
      unfold W4
      show K.mul (B 0 (t + 1)) (K.mul (I K r s) (K.mul (I K s u) (q4 K B t r s u))) = _
      dsimp only
      generalize I K r s = d1; generalize I K s u = d2; generalize q4 K B t r s u = x; generalize B 0 (t + 1) = b; lib_ring
    rw [e5_minors n (sh B), e4_minors K n (sh B), hQ, ← reindex4]
    unfold S5m S4m
    rw [LibDetKernel.sum_split0 K n]
    have Z : ∀ (g : Nat → R), (∀ x, g x = K.zero) → ∀ l, sum (toSemi K) g l = K.zero :=
      fun g hg l => (sum_ext (toSemi K) _ (fun _ => K.zero) hg l).trans (sum_zero (toSemi K) _)
    have hr0 : S4 K (fun s u v w => K.mul (I K 0 s) (K.mul (I K s u) (K.mul (I K u v) (K.mul (I K v w) (m5 K B 0 s u v w))))) (rng (n + 1))
        = S4 K (fun s u v w => K.mul (I K s u) (K.mul (I K u v) (K.mul (I K v w) (m5 K B 0 (s + 1) (u + 1) (v + 1) (w + 1))))) (rng n) := by
      unfold S4
      rw [drop0 K n _ (Z _ (fun u => Z _ (fun v => Z _ (fun w => by show K.mul (I K 0 0) _ = K.zero; rw [I_zero]; exact DetChain.zero_mul' K _) _) _) _)]
      apply sum_ext (toSemi K); intro s
      rw [drop0 K n _ (Z _ (fun v => Z _ (fun w => by
        show K.mul (I K 0 (s + 1)) (K.mul (I K (s + 1) 0) _) = K.zero; rw [I_zero]
        generalize I K 0 (s + 1) = a; generalize K.mul (I K 0 v) (K.mul (I K v w) (m5 K B 0 (s + 1) 0 v w)) = d; show K.mul a (K.mul K.zero d) = K.zero; lib_ring) _) _)]
      apply sum_ext (toSemi K); intro u
      rw [drop0 K n _ (Z _ (fun w => by
        show K.mul (I K 0 (s + 1)) (K.mul (I K (s + 1) (u + 1)) (K.mul (I K (u + 1) 0) _)) = K.zero; rw [I_zero]
        generalize I K 0 (s + 1) = a; generalize I K (s + 1) (u + 1) = b; generalize K.mul (I K 0 w) (m5 K B 0 (s + 1) (u + 1) 0 w) = d
        show K.mul a (K.mul b (K.mul K.zero d)) = K.zero; lib_ring) _)]
      apply sum_ext (toSemi K); intro v
      rw [drop0 K n _ (by
        show K.mul (I K 0 (s + 1)) (K.mul (I K (s + 1) (u + 1)) (K.mul (I K (u + 1) (v + 1)) (K.mul (I K (v + 1) 0) _))) = K.zero; rw [I_zero]
        generalize I K 0 (s + 1) = a; generalize I K (s + 1) (u + 1) = b; generalize I K (u + 1) (v + 1) = c; generalize m5 K B 0 (s + 1) (u + 1) (v + 1) 0 = d
        show K.mul a (K.mul b (K.mul c (K.mul K.zero d))) = K.zero; lib_ring)]
      apply sum_ext (toSemi K); intro w
      dsimp only
      rw [I_0s, I_succ, I_succ, I_succ]
      show K.mul K.one _ = _; exact K.one_mul _
    have hr1 : sum (toSemi K) (fun r => S4 K (fun s u v w => K.mul (I K (r + 1) s) (K.mul (I K s u) (K.mul (I K u v) (K.mul (I K v w) (m5 K B (r + 1) s u v w))))) (rng (n + 1))) (rng n)
        = sum (toSemi K) (fun r => S4 K (fun s u v w => K.mul (I K r s) (K.mul (I K s u) (K.mul (I K u v) (K.mul (I K v w) (m5 K (sh B) r s u v w))))) (rng n)) (rng n) := by
      apply sum_ext (toSemi K); intro r
      unfold S4
      rw [drop0 K n _ (Z _ (fun u => Z _ (fun v => Z _ (fun w => by show K.mul (I K (r + 1) 0) _ = K.zero; rw [I_zero]; exact DetChain.zero_mul' K _) _) _) _)]
      apply sum_ext (toSemi K); intro s
      rw [drop0 K n _ (Z _ (fun v => Z _ (fun w => by
        show K.mul (I K (r + 1) (s + 1)) (K.mul (I K (s + 1) 0) _) = K.zero; rw [I_zero]
        generalize I K (r + 1) (s + 1) = a; generalize K.mul (I K 0 v) (K.mul (I K v w) (m5 K B (r + 1) (s + 1) 0 v w)) = d; show K.mul a (K.mul K.zero d) = K.zero; lib_ring) _) _)]
      apply sum_ext (toSemi K); intro u
      rw [drop0 K n _ (Z _ (fun w => by
        show K.mul (I K (r + 1) (s + 1)) (K.mul (I K (s + 1) (u + 1)) (K.mul (I K (u + 1) 0) _)) = K.zero; rw [I_zero]
        generalize I K (r + 1) (s + 1) = a; generalize I K (s + 1) (u + 1) = b; generalize K.mul (I K 0 w) (m5 K B (r + 1) (s + 1) (u + 1) 0 w) = d
        show K.mul a (K.mul b (K.mul K.zero d)) = K.zero; lib_ring) _)]
      apply sum_ext (toSemi K); intro v
      rw [drop0 K n _ (by
        show K.mul (I K (r + 1) (s + 1)) (K.mul (I K (s + 1) (u + 1)) (K.mul (I K (u + 1) (v + 1)) (K.mul (I K (v + 1) 0) _))) = K.zero; rw [I_zero]
        generalize I K (r + 1) (s + 1) = a; generalize I K (s + 1) (u + 1) = b; generalize I K (u + 1) (v + 1) = c; generalize m5 K B (r + 1) (s + 1) (u + 1) (v + 1) 0 = d
        show K.mul a (K.mul b (K.mul c (K.mul K.zero d))) = K.zero; lib_ring)]
      apply sum_ext (toSemi K); intro w
      dsimp only
      rw [I_succ, I_succ, I_succ, I_succ]; rfl
    rw [hr0, hr1]
    have hm : S4 K (fun s u v w => K.mul (I K s u) (K.mul (I K u v) (K.mul (I K v w) (m5 K B 0 (s + 1) (u + 1) (v + 1) (w + 1))))) (rng n)
        = K.add (K.mul (B 0 0) (S4 K (fun s u v w => K.mul (I K s u) (K.mul (I K u v) (K.mul (I K v w) (m4 K (sh B) s u v w)))) (rng n)))
            (K.neg (S4 K (fun a b c d => K.mul (I K a b) (K.mul (I K b c) (K.mul (I K c d)
              (K.add (K.add (K.add (W4 K B a b c d) (W4 K B b a c d)) (W4 K B c a b d)) (W4 K B d a b c))))) (rng n))) := by
      have hpt : ∀ s u v w, K.mul (I K s u) (K.mul (I K u v) (K.mul (I K v w) (m5 K B 0 (s + 1) (u + 1) (v + 1) (w + 1))))
          = K.add (K.mul (B 0 0) (K.mul (I K s u) (K.mul (I K u v) (K.mul (I K v w) (m4 K (sh B) s u v w)))))
              (K.neg (K.mul (I K s u) (K.mul (I K u v) (K.mul (I K v w)
                (K.add (K.add (K.add (W4 K B s u v w) (W4 K B u s v w)) (W4 K B v s u w)) (W4 K B w s u v)))))) := by
        intro s u v w
        rw [m5_split]; unfold W4
        generalize I K s u = a; generalize I K u v = b; generalize I K v w = c; generalize m4 K (sh B) s u v w = x
        generalize q4 K B s u v w = q1; generalize q4 K B u s v w = q2; generalize q4 K B v s u w = q3; generalize q4 K B w s u v = q4'
        generalize B 0 0 = a0; generalize B 0 (s + 1) = b1; generalize B 0 (u + 1) = b2; generalize B 0 (v + 1) = b3; generalize B 0 (w + 1) = b4
        lib_ring
      rw [S4_ext K _ _ _ hpt]
      have hneg : ∀ (f : Nat → Nat → Nat → Nat → R), S4 K (fun a b c d => K.neg (f a b c d)) (rng n) = K.neg (S4 K f (rng n)) := by
        intro f; unfold S4
        refine Eq.trans (sum_ext (toSemi K) _ _ (fun a => Eq.trans (sum_ext (toSemi K) _ _ (fun b =>
          Eq.trans (sum_ext (toSemi K) _ _ (fun c => LibSum.sum_neg K _ _) _) (LibSum.sum_neg K _ _)) _) (LibSum.sum_neg K _ _)) _) ?_
        exact LibSum.sum_neg K _ _
      have hmul : ∀ (f : Nat → Nat → Nat → Nat → R) (k : R), S4 K (fun a b c d => K.mul k (f a b c d)) (rng n) = K.mul k (S4 K f (rng n)) := by
        intro f k; unfold S4
        refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
        apply sum_ext (toSemi K); intro a
        refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
        apply sum_ext (toSemi K); intro b
        refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
        apply sum_ext (toSemi K); intro c
        exact (mul_sum (toSemi K) _ _ _).symm
      rw [S4_add, hneg, hmul]
    rw [hm]
    unfold S4
    dsimp only
    lib_ring

theorem m5_tp (M : Nat → Nat → R) (r s u v w : Nat) : m5 K (LibScaleTp.tp M) r s u v w = m5 K M r s u v w := by
  unfold m5 d5 d4 d3 LibScaleTp.tp; dsimp only; lib_ring

/-- **e5(Mᵀ) = e5(M)** (any n), hence c₅(Mᵀ) = c₅(M). -/
theorem e5_tp (n : Nat) (M : Nat → Nat → R) : e5 K n (LibScaleTp.tp M) = e5 K n M := by
  rw [e5_minors, e5_minors]; unfold S5m S4
  apply sum_ext (toSemi K); intro r; apply sum_ext (toSemi K); intro s; apply sum_ext (toSemi K); intro u
  apply sum_ext (toSemi K); intro v; apply sum_ext (toSemi K); intro w
  dsimp only; rw [m5_tp]

theorem c_tp5 (n : Nat) (M : Nat → Nat → R) : LibCharPolyC.c K 5 n (LibScaleTp.tp M) = LibCharPolyC.c K 5 n M := by
  rw [c5_e5, c5_e5, e5_tp]

end LibE5Minors

#print axioms LibE5Minors.m5_split
#print axioms LibE5Minors.part4
#print axioms LibE5Minors.reindex4
#print axioms LibE5Minors.e5_minors
#print axioms LibE5Minors.c_tp5

#print axioms LibE5Minors.q4_eq1
#print axioms LibE5Minors.q4_eq2
#print axioms LibE5Minors.q4_eq3
#print axioms LibE5Minors.I_chain
#print axioms LibE5Minors.S4_ext
#print axioms LibE5Minors.S4_add
#print axioms LibE5Minors.S4_sw12
#print axioms LibE5Minors.S4_sw23
#print axioms LibE5Minors.S4_sw34
#print axioms LibE5Minors.drop0
#print axioms LibE5Minors.m5_tp
#print axioms LibE5Minors.e5_tp
