/-
  lib/Holder4.lean — T46 shared library (G1076): Cauchy–Schwarz for sequences and Hölder's inequality with four factors.

  Sequences a b c d : Nat → R, sums S f N = Σ_{k<N} f k (LibLagrangeId.S):
    cs_seq       (Σ a b)² ≤ (Σ a²)(Σ b²)                         (Lagrange's identity)
    holder4      (Σ a b c d)⁴ ≤ (Σ a⁴)(Σ b⁴)(Σ c⁴)(Σ d⁴)          (any entries; Cauchy–Schwarz three times)
  Ordered commutative ring (YMChain.ORing). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LagrangeId
import lib.SqMono
import lib.PascalLC

namespace LibHolder4
open DetChain LibRing LibSum LibSemi YMChain LibLagrangeId LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

theorem nn_add0 {x y : R} (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) :=
  congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ hx hy)

theorem sum_nonneg' (f : Nat → R) (h : ∀ k, O.le K.zero (f k)) : ∀ l : List Nat, O.le K.zero (sum (toSemi K) f l)
  | [] => O.le_refl _
  | k :: l => nn_add0 K O (h k) (sum_nonneg' f h l)

theorem sq_nn0 (t : R) : O.le K.zero (K.mul t t) := by
  cases O.le_total K.zero t with
  | inl h => exact O.mul_nonneg _ _ h h
  | inr h =>
    have hn : O.le K.zero (K.neg t) :=
      congr_le K O (show K.add t (K.neg t) = K.zero by lib_ring) (show K.add K.zero (K.neg t) = K.neg t by lib_ring)
        (O.add_le_add _ _ _ _ h (O.le_refl (K.neg t)))
    exact congr_le K O rfl (by lib_ring) (O.mul_nonneg _ _ hn hn)

/-- **Cauchy–Schwarz for sequences.** -/
theorem cs_seq (a b : Nat → R) (N : Nat) :
    O.le (K.mul (S K (fun i => K.mul (a i) (b i)) N) (S K (fun i => K.mul (a i) (b i)) N))
      (K.mul (S K (fun i => K.mul (a i) (a i)) N) (S K (fun i => K.mul (b i) (b i)) N)) := by
  have h := lagrange_id K a b N
  have hn : O.le K.zero (S K (fun j => S K (fun i => K.mul (K.add (K.mul (a i) (b j)) (K.neg (K.mul (a j) (b i))))
      (K.add (K.mul (a i) (b j)) (K.neg (K.mul (a j) (b i))))) j) N) :=
    sum_nonneg' K O _ (fun j => sum_nonneg' K O _ (fun i => sq_nn0 K O _) _) _
  rw [← h] at hn
  exact congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ hn (O.le_refl (K.mul (S K (fun i => K.mul (a i) (b i)) N) (S K (fun i => K.mul (a i) (b i)) N))))

theorem S_nonneg (f : Nat → R) (h : ∀ k, O.le K.zero (f k)) (N : Nat) : O.le K.zero (S K f N) := sum_nonneg' K O f h _

theorem le_mul2 {x X y Y : R} (hx : O.le x X) (hy : O.le y Y) (hy0 : O.le K.zero y) (hX0 : O.le K.zero X) :
    O.le (K.mul x y) (K.mul X Y) :=
  O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ hx hy0)
    (congr_le K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right _ _ _ hy hX0))

/-- **Hölder with four factors**: (Σabcd)⁴ ≤ Σa⁴ Σb⁴ Σc⁴ Σd⁴. -/
theorem holder4 (a b c d : Nat → R) (N : Nat) :
    O.le (K.mul (K.mul (S K (fun i => K.mul (K.mul (a i) (b i)) (K.mul (c i) (d i))) N) (S K (fun i => K.mul (K.mul (a i) (b i)) (K.mul (c i) (d i))) N))
        (K.mul (S K (fun i => K.mul (K.mul (a i) (b i)) (K.mul (c i) (d i))) N) (S K (fun i => K.mul (K.mul (a i) (b i)) (K.mul (c i) (d i))) N)))
      (K.mul (K.mul (S K (fun i => K.mul (K.mul (a i) (a i)) (K.mul (a i) (a i))) N) (S K (fun i => K.mul (K.mul (b i) (b i)) (K.mul (b i) (b i))) N))
        (K.mul (S K (fun i => K.mul (K.mul (c i) (c i)) (K.mul (c i) (c i))) N) (S K (fun i => K.mul (K.mul (d i) (d i)) (K.mul (d i) (d i))) N))) := by
  -- (1) (Σ uv)² ≤ Σu² Σv², u = ab, v = cd
  have h1 := cs_seq K O (fun i => K.mul (a i) (b i)) (fun i => K.mul (c i) (d i)) N
  -- (2), (3)
  have h2 := cs_seq K O (fun i => K.mul (a i) (a i)) (fun i => K.mul (b i) (b i)) N
  have h3 := cs_seq K O (fun i => K.mul (c i) (c i)) (fun i => K.mul (d i) (d i)) N
  have hU : O.le K.zero (S K (fun i => K.mul (K.mul (a i) (b i)) (K.mul (a i) (b i))) N) := S_nonneg K O _ (fun _ => sq_nn0 K O _) N
  have hV : O.le K.zero (S K (fun i => K.mul (K.mul (c i) (d i)) (K.mul (c i) (d i))) N) := S_nonneg K O _ (fun _ => sq_nn0 K O _) N
  have sq1 := LibSqMono.sq_le_sq_O K O (sq_nn0 K O _) h1
  -- (Σu²)² ≤ Σa⁴Σb⁴ and (Σv²)² ≤ Σc⁴Σd⁴, in the shapes of h2, h3
  have h2' : O.le (K.mul (S K (fun i => K.mul (K.mul (a i) (b i)) (K.mul (a i) (b i))) N) (S K (fun i => K.mul (K.mul (a i) (b i)) (K.mul (a i) (b i))) N))
      (K.mul (S K (fun i => K.mul (K.mul (a i) (a i)) (K.mul (a i) (a i))) N) (S K (fun i => K.mul (K.mul (b i) (b i)) (K.mul (b i) (b i))) N)) := by
    have e : S K (fun i => K.mul (K.mul (a i) (b i)) (K.mul (a i) (b i))) N = S K (fun i => K.mul (K.mul (a i) (a i)) (K.mul (b i) (b i))) N :=
      sum_ext (toSemi K) _ _ (fun i => by lib_ring) _
    rw [e]; exact h2
  have h3' : O.le (K.mul (S K (fun i => K.mul (K.mul (c i) (d i)) (K.mul (c i) (d i))) N) (S K (fun i => K.mul (K.mul (c i) (d i)) (K.mul (c i) (d i))) N))
      (K.mul (S K (fun i => K.mul (K.mul (c i) (c i)) (K.mul (c i) (c i))) N) (S K (fun i => K.mul (K.mul (d i) (d i)) (K.mul (d i) (d i))) N)) := by
    have e : S K (fun i => K.mul (K.mul (c i) (d i)) (K.mul (c i) (d i))) N = S K (fun i => K.mul (K.mul (c i) (c i)) (K.mul (d i) (d i))) N :=
      sum_ext (toSemi K) _ _ (fun i => by lib_ring) _
    rw [e]; exact h3
  have hP : O.le K.zero (K.mul (S K (fun i => K.mul (K.mul (a i) (a i)) (K.mul (a i) (a i))) N) (S K (fun i => K.mul (K.mul (b i) (b i)) (K.mul (b i) (b i))) N)) :=
    O.le_trans _ _ _ (sq_nn0 K O _) h2'
  have prod := le_mul2 K O h2' h3' (sq_nn0 K O _) hP
  exact O.le_trans _ _ _ (congr_le K O rfl (by lib_ring) sq1) prod

end LibHolder4

#print axioms LibHolder4.cs_seq
#print axioms LibHolder4.holder4

#print axioms LibHolder4.nn_add0
#print axioms LibHolder4.sum_nonneg'
#print axioms LibHolder4.sq_nn0
#print axioms LibHolder4.S_nonneg
#print axioms LibHolder4.le_mul2
