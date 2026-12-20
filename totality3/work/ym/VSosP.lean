/-
  ym/VSosP — T45, G78m 6f-A′-2c, tool: nonnegative polynomial expressions in two variables N ≥ 0, w ≥ 0 with 4N·w ≤ 5, 9w ≤ 1,
  as data (constants, N, w, sums, products, squares of arbitrary ring expressions, 5 − 4N·w, 1 − 9w), and signed combinations
  Σ ± p_k·g(j_k) of such expressions with perturbed values g(j) near V − (N + j)²·S.
    nn        0 ≤ eval (toE p)
    low       Σ ± p_k·g(j_k) ≥ V·Σ ± p_k − S·Σ ± p_k(N + j_k)² − η·Σ p_k     if |g(j) − (V − (N + j)²S)| ≤ η
    cert      0 ≤ Σ ± p_k·g(j_k) from two kernel-checked identities (V at the two ends of its range)
  Lean 4 core only, no axioms.
-/
import ym.RingD
import ym.VOneCut

namespace VSosP

open DetChain LibRing YMChain SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

inductive P where
  | c : Nat → P
  | n : P
  | w : P
  | add : P → P → P
  | mul : P → P → P
  | pw : P → Nat → P
  | sq : E → P
  | h1 : P
  | h9 : P

def toE : P → E
  | .c k => .const (Int.ofNat k)
  | .n => .var 0
  | .w => .var 1
  | .add a b => .add (toE a) (toE b)
  | .mul a b => .mul (toE a) (toE b)
  | .pw a k => .pow (toE a) k
  | .sq e => .mul e e
  | .h1 => .sub (.const 5) (.mul (.const 4) (.mul (.var 0) (.var 1)))
  | .h9 => .sub .one (.mul (.const 9) (.var 1))

/-- the assumptions on the two variables -/
structure Dom (ρ : Nat → R) : Prop where
  o1 : O.le K.zero K.one
  n0 : O.le K.zero (ρ 0)
  w0 : O.le K.zero (ρ 1)
  nw : O.le (K.mul (cN K 4) (K.mul (ρ 0) (ρ 1))) (cN K 5)
  w9 : O.le (K.mul (cN K 9) (ρ 1)) K.one

theorem castN_eq : ∀ k, LibRing.castN K k = cN K k
  | 0 => rfl
  | k + 1 => by
    show K.add K.one (LibRing.castN K k) = K.add K.one (cN K k)
    rw [castN_eq k]

theorem pw_nn (a : R) (h1 : O.le K.zero K.one) (h : O.le K.zero a) : ∀ k, O.le K.zero (LibRing.pw K a k)
  | 0 => h1
  | k + 1 => O.mul_nonneg _ _ (pw_nn a h1 h k) h

theorem nn (ρ : Nat → R) (H : Dom K O ρ) : ∀ p : P, O.le K.zero (eval K ρ (toE p))
  | .c k => by
    show O.le K.zero (LibRing.castN K k)
    rw [castN_eq]
    exact B2Box.cN_nn K O H.o1 k
  | .n => H.n0
  | .w => H.w0
  | .add a b => HeatGoodL.add_nn K O _ _ (nn ρ H a) (nn ρ H b)
  | .mul a b => O.mul_nonneg _ _ (nn ρ H a) (nn ρ H b)
  | .pw a k => pw_nn K O _ H.o1 (nn ρ H a) k
  | .sq e => QuatUnit.sq_nn K O (eval K ρ e)
  | .h1 => by
    have h := VHPart.le_sub K O _ _ H.nw
    rw [← castN_eq K 4, ← castN_eq K 5] at h
    exact h
  | .h9 => by
    have h := VHPart.le_sub K O _ _ H.w9
    rw [← castN_eq K 9] at h
    exact h

/-! ## signed combinations -/

abbrev Tm := Bool × P × Nat

def sE (s : Bool) (e : E) : E := cond s e (.neg e)

/-- Σ ± p_k -/
def sumS : List Tm → E
  | [] => .zero
  | (s, p, _) :: r => .add (sE s (toE p)) (sumS r)

/-- Σ ± p_k·(N + j_k)² -/
def sumJ : List Tm → E
  | [] => .zero
  | (s, p, j) :: r => .add (sE s (.mul (toE p) (.mul (.add (.var 0) (.const (Int.ofNat j))) (.add (.var 0) (.const (Int.ofNat j)))))) (sumJ r)

/-- Σ p_k -/
def sumP : List Tm → E
  | [] => .zero
  | (_, p, _) :: r => .add (toE p) (sumP r)

def sR (s : Bool) (x : R) : R := cond s x (K.neg x)

/-- Σ ± p_k·g(j_k) -/
def valG (ρ : Nat → R) (g : Nat → R) : List Tm → R
  | [] => K.zero
  | (s, p, j) :: r => K.add (sR K s (K.mul (eval K ρ (toE p)) (g j))) (valG ρ g r)

theorem eval_sE (ρ : Nat → R) (s : Bool) (e : E) : eval K ρ (sE s e) = sR K s (eval K ρ e) := by
  cases s with
  | true => rfl
  | false => rfl

/-- one term -/
theorem low1 (s : Bool) (p g V S η n2 : R) (hp : O.le K.zero p)
    (hl : O.le (K.add (K.add V (K.neg (K.mul n2 S))) (K.neg η)) g) (hu : O.le g (K.add (K.add V (K.neg (K.mul n2 S))) η)) :
    O.le K.zero (K.add (sR K s (K.mul p g)) (K.neg (K.add (K.add (K.mul V (sR K s p)) (K.neg (K.mul S (sR K s (K.mul p n2))))) (K.neg (K.mul η p))))) := by
  cases s with
  | true =>
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ hp (VHPart.le_sub K O _ _ hl)) (R2aAbs.leq K O _ _ ?_)
    show _ = K.add (K.mul p g) (K.neg (K.add (K.add (K.mul V p) (K.neg (K.mul S (K.mul p n2)))) (K.neg (K.mul η p))))
    lib_ring
  | false =>
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ hp (VHPart.le_sub K O _ _ hu)) (R2aAbs.leq K O _ _ ?_)
    show _ = K.add (K.neg (K.mul p g)) (K.neg (K.add (K.add (K.mul V (K.neg p)) (K.neg (K.mul S (K.neg (K.mul p n2))))) (K.neg (K.mul η p))))
    lib_ring

def NJ (ρ : Nat → R) (j : Nat) : R := K.add (ρ 0) (cN K j)

/-- g is within η of V − (N + j)²·S on the indices used -/
def Near (ρ : Nat → R) (g : Nat → R) (V S η : R) (j : Nat) : Prop :=
  O.le (K.add (K.add V (K.neg (K.mul (K.mul (NJ K ρ j) (NJ K ρ j)) S))) (K.neg η)) (g j)
    ∧ O.le (g j) (K.add (K.add V (K.neg (K.mul (K.mul (NJ K ρ j) (NJ K ρ j)) S))) η)

theorem low (ρ : Nat → R) (H : Dom K O ρ) (g : Nat → R) (V S η : R) : ∀ L : List Tm, (∀ t, t ∈ L → Near K O ρ g V S η t.2.2) →
    O.le K.zero (K.add (valG K ρ g L) (K.neg (K.add (K.add (K.mul V (eval K ρ (sumS L))) (K.neg (K.mul S (eval K ρ (sumJ L)))))
      (K.neg (K.mul η (eval K ρ (sumP L)))))))
  | [], _ => by
    refine R2aAbs.leq K O _ _ ?_
    show K.zero = K.add K.zero (K.neg (K.add (K.add (K.mul V K.zero) (K.neg (K.mul S K.zero))) (K.neg (K.mul η K.zero))))
    lib_ring
  | (s, p, j) :: r, h => by
    have ih := low ρ H g V S η r (fun t ht => h t (List.Mem.tail _ ht))
    have hj := h (s, p, j) (List.Mem.head _)
    have t := HeatGoodL.add_nn K O _ _ (low1 K O s (eval K ρ (toE p)) (g j) V S η _ (nn K O ρ H p) hj.1 hj.2) ih
    refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
    have e1 : eval K ρ (sumS ((s, p, j) :: r)) = K.add (sR K s (eval K ρ (toE p))) (eval K ρ (sumS r)) := by
      show K.add (eval K ρ (sE s (toE p))) _ = _
      rw [eval_sE]
    have e2 : eval K ρ (sumJ ((s, p, j) :: r)) = K.add (sR K s (K.mul (eval K ρ (toE p)) (K.mul (NJ K ρ j) (NJ K ρ j)))) (eval K ρ (sumJ r)) := by
      show K.add (eval K ρ (sE s _)) _ = _
      rw [eval_sE]
      show K.add (sR K s (K.mul (eval K ρ (toE p)) (K.mul (K.add (ρ 0) (LibRing.castN K j)) (K.add (ρ 0) (LibRing.castN K j))))) _ = _
      rw [castN_eq]
      rfl
    have e3 : eval K ρ (sumP ((s, p, j) :: r)) = K.add (eval K ρ (toE p)) (eval K ρ (sumP r)) := rfl
    have e4 : valG K ρ g ((s, p, j) :: r) = K.add (sR K s (K.mul (eval K ρ (toE p)) (g j))) (valG K ρ g r) := rfl
    rw [e1, e2, e3, e4]
    generalize sR K s (K.mul (eval K ρ (toE p)) (g j)) = a1
    generalize sR K s (K.mul (eval K ρ (toE p)) (K.mul (NJ K ρ j) (NJ K ρ j))) = a2
    generalize sR K s (eval K ρ (toE p)) = a3
    generalize eval K ρ (toE p) = a4
    generalize eval K ρ (sumS r) = b1
    generalize eval K ρ (sumJ r) = b2
    generalize eval K ρ (sumP r) = b3
    generalize valG K ρ g r = b4
    lib_ring

/-- the left side of a certificate: v·Σ± p − d·Σ± p(N + j)² − h·Σ p -/
def lhs (m : Nat) (v d h : E) (L : List Tm) : E :=
  .mul (.const (Int.ofNat m)) (.sub (.sub (.mul v (sumS L)) (.mul d (sumJ L))) (.mul h (sumP L)))

/-- **the sign of a combination from two certificates** (d > 0; d·V between v₀·S and v₁·S; d·η ≤ h·S) -/
theorem cert (h10 : K.one ≠ K.zero) (ρ : Nat → R) (H : Dom K O ρ) (g : Nat → R) (V S η : R) (L : List Tm) (m m' : Nat) (v0 v1 d h : E) (p0 p1 : P)
    (c0 : RingD.check (lhs (m + 1) v0 d h L) (toE p0) = true) (c1 : RingD.check (lhs (m' + 1) v1 d h L) (toE p1) = true)
    (hd : YMChain.Pos K O (eval K ρ d)) (hS : O.le K.zero S)
    (hV0 : O.le (K.mul (eval K ρ v0) S) (K.mul (eval K ρ d) V)) (hV1 : O.le (K.mul (eval K ρ d) V) (K.mul (eval K ρ v1) S))
    (hη : O.le (K.mul (eval K ρ d) η) (K.mul (eval K ρ h) S))
    (hg : ∀ t, t ∈ L → Near K O ρ g V S η t.2.2) : O.le K.zero (valG K ρ g L) := by
  have lw := O.mul_nonneg _ _ hd.1 (low K O ρ H g V S η L hg)
  have sp := sumP_nn L
  have sη := O.mul_nonneg _ _ (VHPart.le_sub K O _ _ hη) sp
  have e0 := RingD.sound K ρ _ _ c0
  have e1 := RingD.sound K ρ _ _ c1
  have n0 := nn K O ρ H p0
  have n1 := nn K O ρ H p1
  rw [← e0] at n0
  rw [← e1] at n1
  have mp := B2Box.pos_succ K O H.o1 h10 m
  have mp' := B2Box.pos_succ K O H.o1 h10 m'
  have f : ∀ (m : Nat) (v : E), eval K ρ (lhs (m + 1) v d h L) = K.mul (cN K (m + 1))
      (K.add (K.add (K.mul (eval K ρ v) (eval K ρ (sumS L))) (K.neg (K.mul (eval K ρ d) (eval K ρ (sumJ L))))) (K.neg (K.mul (eval K ρ h) (eval K ρ (sumP L))))) := by
    intro m v
    show K.mul (LibRing.castN K (m + 1)) _ = _
    rw [castN_eq]
    rfl
  rw [f] at n0 n1
  have m0 := O.mul_nonneg _ _ (B2Box.nn_cancel K O _ _ mp n0) hS
  have m1 := O.mul_nonneg _ _ (B2Box.nn_cancel K O _ _ mp' n1) hS
  apply B2Box.nn_cancel K O _ _ hd
  cases O.le_total K.zero (eval K ρ (sumS L)) with
  | inl hs =>
    have t := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ lw sη) (HeatGoodL.add_nn K O _ _ m0 (O.mul_nonneg _ _ (VHPart.le_sub K O _ _ hV0) hs))
    refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
    generalize eval K ρ (sumS L) = a1
    generalize eval K ρ (sumJ L) = a2
    generalize eval K ρ (sumP L) = a3
    generalize eval K ρ v0 = b1
    generalize eval K ρ d = b2
    generalize eval K ρ h = b3
    generalize valG K ρ g L = b4
    lib_ring
  | inr hs =>
    have t := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ lw sη)
      (HeatGoodL.add_nn K O _ _ m1 (O.mul_nonneg _ _ (VHPart.le_sub K O _ _ hV1) (VOneCut.nn_of_np K O _ hs)))
    refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
    generalize eval K ρ (sumS L) = a1
    generalize eval K ρ (sumJ L) = a2
    generalize eval K ρ (sumP L) = a3
    generalize eval K ρ v1 = b1
    generalize eval K ρ d = b2
    generalize eval K ρ h = b3
    generalize valG K ρ g L = b4
    lib_ring
where
  sumP_nn : ∀ L : List Tm, O.le K.zero (eval K ρ (sumP L))
    | [] => O.le_refl _
    | (_, p, _) :: r => HeatGoodL.add_nn K O _ _ (nn K O ρ H p) (sumP_nn r)

end VSosP

#print axioms VSosP.nn
#print axioms VSosP.low
#print axioms VSosP.cert
