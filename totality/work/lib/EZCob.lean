/-
  lib/EZCob.lean — T46 shared library: the Eilenberg–Zilber pull-back is a cochain map (agent1 SC S4e, Künneth).
  For every cochain θ on X × Y and simplices x :: a (P + 1 vertices), y :: b (Q + 1 vertices), (P, Q) ≠ (0, 0),
      EZ^*(δθ)(x::a, y::b) = δ⊗(EZ^*θ)(x::a, y::b)
  where δ⊗ = Σ_i (−1)^i (d_i a ⊗ b) + (−1)^P Σ_j (−1)^j (a ⊗ d_j b) (no a-faces when P = 0, no b-faces when Q = 0).
  Proof: the first-step recursion of EZ^* (lib/EZRec), the cone formula (lib/ConeVertex), induction on P then Q.
    ez_rec_a, ez_rec_b      the recursion with the edge cases folded in (Aside, Bside)
    tz_a, tz_b              δ⊗ written with Aside, Bside
    ez_cob_0q, ez_cob_p0, ez_cob_pq, ez_cob
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZCobAux

namespace LibEZCob
open DetChain LibRing LibSum SimpCup SimpCob LibShufPath LibAWEZ LibShufSign LibConeVertex LibEZRec LibEZCobAux

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat)

def Aside : Nat → Nat → (List Nat → R) → List Nat → List Nat → R
  | 0, _, _, _, _ => K.zero
  | p + 1, q, θ, c, b => ezp K pr p (q + 1) θ c b

def Bside (p : Nat) : Nat → (List Nat → R) → List Nat → List Nat → R
  | 0, _, _, _ => K.zero
  | q + 1, θ, a, c => ezp K pr (p + 1) q θ a c

theorem ez_rec_a (p q : Nat) (θ : List Nat → R) (x : Nat) (c : List Nat) (y : Nat) (b : List Nat) :
    ezp K pr p (q + 1) θ (x :: c) (y :: b)
      = K.add (Aside K pr p q (hc (pr x y) θ) c (y :: b)) (K.mul (sg K p) (ezp K pr p q (hc (pr x y) θ) (x :: c) b)) := by
  cases p with
  | zero =>
    rw [ez_rec_p0]
    show _ = K.add K.zero (K.mul K.one _)
    lib_ring
  | succ p => exact ez_rec K pr p q θ x c y b

theorem ez_rec_b (p q : Nat) (θ : List Nat → R) (x : Nat) (a : List Nat) (y : Nat) (c : List Nat) :
    ezp K pr (p + 1) q θ (x :: a) (y :: c)
      = K.add (ezp K pr p q (hc (pr x y) θ) a (y :: c)) (K.mul (sg K (p + 1)) (Bside K pr p q (hc (pr x y) θ) (x :: a) c)) := by
  cases q with
  | zero =>
    rw [ez_rec_q0]
    show _ = K.add _ (K.mul _ K.zero)
    lib_ring
  | succ q => exact ez_rec K pr p q θ x a y c

theorem sum_sg_zero : ∀ l : List Nat, sum (toSemi K) (fun i => K.mul (sg K i) K.zero) l = K.zero
  | [] => rfl
  | i :: l => by
    show K.add (K.mul (sg K i) K.zero) (sum (toSemi K) (fun i => K.mul (sg K i) K.zero) l) = K.zero
    rw [sum_sg_zero l]; lib_ring

theorem tz_a (p q : Nat) (θ : List Nat → R) (a b : List Nat) :
    tz K pr p (q + 1) θ a b
      = K.add (sum (toSemi K) (fun i => K.mul (sg K i) (Aside K pr p q θ (del a i) b)) (rng (p + 1)))
          (K.mul (sg K p) (TB K pr p q θ a b)) := by
  cases p with
  | zero =>
    show TB K pr 0 q θ a b = K.add (sum (toSemi K) (fun i => K.mul (sg K i) K.zero) (rng 1)) (K.mul K.one (TB K pr 0 q θ a b))
    rw [sum_sg_zero]; lib_ring
  | succ p => rfl

theorem tz_b (p q : Nat) (θ : List Nat → R) (a b : List Nat) :
    tz K pr (p + 1) q θ a b
      = K.add (TA K pr p q θ a b)
          (K.mul (sg K (p + 1)) (sum (toSemi K) (fun j => K.mul (sg K j) (Bside K pr p q θ a (del b j))) (rng (q + 1)))) := by
  cases q with
  | zero =>
    show TA K pr p 0 θ a b = K.add (TA K pr p 0 θ a b) (K.mul (sg K (p + 1)) (sum (toSemi K) (fun j => K.mul (sg K j) K.zero) (rng 1)))
    rw [sum_sg_zero]; lib_ring
  | succ q => rfl

/-- bidegree (0, q + 1). -/
theorem ez_cob_0q : ∀ (q : Nat) (θ : List Nat → R) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat),
    a.length = 0 → b.length = q + 1 →
    ezp K pr 0 (q + 1) (cob K (0 + (q + 1)) θ) (x :: a) (y :: b) = tz K pr 0 (q + 1) θ (x :: a) (y :: b)
  | _, _, _, _ :: _, _, _, h, _ => nomatch h
  | _, _, _, [], _, [], _, h => nomatch h
  | q, θ, x, [], y, y1 :: b1, _, hb => by
    have hc1 : ezp K pr 0 q (hc (pr x y) (cob K (0 + (q + 1)) θ)) [x] (y1 :: b1)
        = sub K (ezp K pr 0 q θ [x] (y1 :: b1)) (ezp K pr 0 q (cob K (0 + q) (hc (pr x y) θ)) [x] (y1 :: b1)) :=
      ezp_cone K pr 0 q (0 + q) (pr x y) θ [x] (y1 :: b1)
    rw [ez_rec_p0, hc1]
    show _ = TB K pr 0 q θ [x] (y :: y1 :: b1)
    rw [TB_shift]
    have key : ezp K pr 0 q (cob K (0 + q) (hc (pr x y) θ)) [x] (y1 :: b1)
        = sum (toSemi K) (fun j => K.mul (sg K j) (ezp K pr 0 q θ [x] (y :: del (y1 :: b1) j))) (rng (q + 1)) := by
      cases q with
      | zero =>
        show K.add (K.mul K.one (K.add (K.mul K.one (θ [pr x y])) K.zero)) K.zero
          = K.add (K.mul K.one (K.add (K.mul K.one (θ [pr x y])) K.zero)) K.zero
        rfl
      | succ q' =>
        rw [ez_cob_0q q' (hc (pr x y) θ) x [] y1 b1 rfl (Nat.succ.inj hb)]
        show TB K pr 0 q' (hc (pr x y) θ) [x] (y1 :: b1) = _
        exact sum_ext (toSemi K) _ _ (fun j => by
          show K.mul (sg K j) (ezp K pr 0 q' (hc (pr x y) θ) [x] (del (y1 :: b1) j))
            = K.mul (sg K j) (ezp K pr 0 (q' + 1) θ [x] (y :: del (y1 :: b1) j))
          rw [ez_rec_p0]) _
    rw [key]

/-- bidegree (p + 1, 0). -/
theorem ez_cob_p0 : ∀ (p : Nat) (θ : List Nat → R) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat),
    a.length = p + 1 → b.length = 0 →
    ezp K pr (p + 1) 0 (cob K (p + 1 + 0) θ) (x :: a) (y :: b) = tz K pr (p + 1) 0 θ (x :: a) (y :: b)
  | _, _, _, _, _, _ :: _, _, h => nomatch h
  | _, _, _, [], _, [], h, _ => nomatch h
  | p, θ, x, x1 :: a1, y, [], ha, _ => by
    rw [ez_rec_q0, ezp_cone K pr p 0 p (pr x y) θ (x1 :: a1) [y]]
    show _ = TA K pr p 0 θ (x :: x1 :: a1) [y]
    rw [TA_shift]
    have key : ezp K pr p 0 (cob K p (hc (pr x y) θ)) (x1 :: a1) [y]
        = sum (toSemi K) (fun i => K.mul (sg K i) (ezp K pr p 0 θ (x :: del (x1 :: a1) i) [y])) (rng (p + 1)) := by
      cases p with
      | zero =>
        show K.add (K.mul K.one (K.add (K.mul K.one (θ [pr x y])) K.zero)) K.zero
          = K.add (K.mul K.one (K.add (K.mul K.one (θ [pr x y])) K.zero)) K.zero
        rfl
      | succ p' =>
        rw [ez_cob_p0 p' (hc (pr x y) θ) x1 a1 y [] (Nat.succ.inj ha) rfl]
        show TA K pr p' 0 (hc (pr x y) θ) (x1 :: a1) [y] = _
        exact sum_ext (toSemi K) _ _ (fun i => by
          show K.mul (sg K i) (ezp K pr p' 0 (hc (pr x y) θ) (del (x1 :: a1) i) [y])
            = K.mul (sg K i) (ezp K pr (p' + 1) 0 θ (x :: del (x1 :: a1) i) [y])
          rw [ez_rec_q0]) _
    rw [key]

def St (P Q : Nat) : Prop := ∀ (θ : List Nat → R) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat),
  a.length = P → b.length = Q → ezp K pr P Q (cob K (P + Q) θ) (x :: a) (y :: b) = tz K pr P Q θ (x :: a) (y :: b)

/-- bidegree (p + 1, q + 1) from (p, q + 1) and (p + 1, q). -/
theorem ez_cob_pq (p q : Nat) (ihA : St K pr p (q + 1)) (ihB : St K pr (p + 1) q) : St K pr (p + 1) (q + 1) := by
  intro θ x a y b ha hb
  cases a with
  | nil => exact nomatch ha
  | cons x1 a1 =>
  cases b with
  | nil => exact nomatch hb
  | cons y1 b1 =>
  have hA := ihA (hc (pr x y) θ) x1 a1 y (y1 :: b1) (Nat.succ.inj ha) hb
  have hB := ihB (hc (pr x y) θ) x (x1 :: a1) y1 b1 ha (Nat.succ.inj hb)
  have hA' : ezp K pr p (q + 1) (cob K (p + 1 + q) (hc (pr x y) θ)) (x1 :: a1) (y :: y1 :: b1)
      = tz K pr p (q + 1) (hc (pr x y) θ) (x1 :: a1) (y :: y1 :: b1) := by
    rw [succ_add' p q]; exact hA
  have hc1 : ezp K pr p (q + 1) (hc (pr x y) (cob K (p + 1 + (q + 1)) θ)) (x1 :: a1) (y :: y1 :: b1)
      = sub K (ezp K pr p (q + 1) θ (x1 :: a1) (y :: y1 :: b1))
          (ezp K pr p (q + 1) (cob K (p + 1 + q) (hc (pr x y) θ)) (x1 :: a1) (y :: y1 :: b1)) :=
    ezp_cone K pr p (q + 1) (p + 1 + q) (pr x y) θ _ _
  have hc2 : ezp K pr (p + 1) q (hc (pr x y) (cob K (p + 1 + (q + 1)) θ)) (x :: x1 :: a1) (y1 :: b1)
      = sub K (ezp K pr (p + 1) q θ (x :: x1 :: a1) (y1 :: b1))
          (ezp K pr (p + 1) q (cob K (p + 1 + q) (hc (pr x y) θ)) (x :: x1 :: a1) (y1 :: b1)) :=
    ezp_cone K pr (p + 1) q (p + 1 + q) (pr x y) θ _ _
  rw [ez_rec, hc1, hc2, hA', hB]
  rw [tz_a, tz_b, TB_shift, TA_shift]
  show _ = K.add (TA K pr p (q + 1) θ (x :: x1 :: a1) (y :: y1 :: b1))
    (K.mul (sg K (p + 1)) (TB K pr (p + 1) q θ (x :: x1 :: a1) (y :: y1 :: b1)))
  rw [TA_shift, TB_shift]
  have eA : sum (toSemi K) (fun i => K.mul (sg K i) (ezp K pr p (q + 1) θ (x :: del (x1 :: a1) i) (y :: y1 :: b1))) (rng (p + 1))
      = sum (toSemi K) (fun i => K.mul (sg K i) (K.add (Aside K pr p q (hc (pr x y) θ) (del (x1 :: a1) i) (y :: y1 :: b1))
          (K.mul (sg K p) (ezp K pr p q (hc (pr x y) θ) (x :: del (x1 :: a1) i) (y1 :: b1))))) (rng (p + 1)) :=
    sum_ext (toSemi K) _ _ (fun i => by
      show K.mul (sg K i) (ezp K pr p (q + 1) θ (x :: del (x1 :: a1) i) (y :: y1 :: b1)) = _
      rw [ez_rec_a]) _
  have eB : sum (toSemi K) (fun j => K.mul (sg K j) (ezp K pr (p + 1) q θ (x :: x1 :: a1) (y :: del (y1 :: b1) j))) (rng (q + 1))
      = sum (toSemi K) (fun j => K.mul (sg K j) (K.add (ezp K pr p q (hc (pr x y) θ) (x1 :: a1) (y :: del (y1 :: b1) j))
          (K.mul (sg K (p + 1)) (Bside K pr p q (hc (pr x y) θ) (x :: x1 :: a1) (del (y1 :: b1) j))))) (rng (q + 1)) :=
    sum_ext (toSemi K) _ _ (fun j => by
      show K.mul (sg K j) (ezp K pr (p + 1) q θ (x :: x1 :: a1) (y :: del (y1 :: b1) j)) = _
      rw [ez_rec_b]) _
  rw [eA, eB, sum_lin, sum_lin]
  have hs : sg K (p + 1) = K.neg (sg K p) := rfl
  rw [hs]
  show K.add (K.add (ezp K pr p (q + 1) θ (x1 :: a1) (y :: y1 :: b1)) (K.neg _))
      (K.mul (K.neg (sg K p)) (K.add (ezp K pr (p + 1) q θ (x :: x1 :: a1) (y1 :: b1)) (K.neg _)))
    = K.add (K.add _ (K.neg _)) (K.mul (K.neg (sg K p)) (K.add _ (K.neg _)))
  lib_ring

theorem ez_cob_succ (p : Nat) (ih : ∀ q, St K pr p (q + 1)) (h0 : St K pr (p + 1) 0) : ∀ q, St K pr (p + 1) (q + 1)
  | 0 => ez_cob_pq K pr p 0 (ih 0) h0
  | q + 1 => ez_cob_pq K pr p (q + 1) (ih (q + 1)) (ez_cob_succ p ih h0 q)

theorem ez_cob_all : ∀ p q, St K pr p (q + 1)
  | 0 => fun q => ez_cob_0q K pr q
  | p + 1 => ez_cob_succ K pr p (ez_cob_all p) (ez_cob_p0 K pr p)

/-- **EZ^* is a cochain map**: for (P, Q) ≠ (0, 0), EZ^*(δθ)(x::a, y::b) = δ⊗(EZ^*θ)(x::a, y::b). -/
theorem ez_cob (P Q : Nat) (hPQ : 1 ≤ P + Q) (θ : List Nat → R) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat)
    (ha : a.length = P) (hb : b.length = Q) :
    ezp K pr P Q (cob K (P + Q) θ) (x :: a) (y :: b) = tz K pr P Q θ (x :: a) (y :: b) := by
  cases Q with
  | succ q => exact ez_cob_all K pr P q θ x a y b ha hb
  | zero =>
    cases P with
    | zero => exact absurd hPQ (Nat.not_succ_le_zero 0)
    | succ p => exact ez_cob_p0 K pr p θ x a y b ha hb

end LibEZCob

#print axioms LibEZCob.ez_rec_a
#print axioms LibEZCob.ez_rec_b
#print axioms LibEZCob.tz_a
#print axioms LibEZCob.tz_b
#print axioms LibEZCob.ez_cob_0q
#print axioms LibEZCob.ez_cob_p0
#print axioms LibEZCob.ez_cob_pq
#print axioms LibEZCob.ez_cob
