/-
  ym/HeadBound — T45, G78g route (B): length-independent head bounds for one MK step of a reference. The truncation
  trL X N L (length L, zeros after N) has the same coefficients as the finite list of the first N coefficients, so
  by MkExt.mk_ext its MK step is that of a fixed finite list. Lean 4 core only, no axioms.
-/
import ym.HeatTrunc
import ym.MkExt

namespace HeadBound

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- the truncation and the finite head list have the same coefficients (N ≤ L) -/
theorem co_trL_lmap (X : List R) (N L : Nat) (hNL : N ≤ L) (k : Nat) :
    co K (HeatTrunc.trL K X N L) k = co K (lmap (fun j => co K X j) 0 N) k := by
  unfold HeatTrunc.trL
  cases Nat.lt_or_ge k N with
  | inl h =>
    rw [RatioStep.co_lmap K _ L 0 k (Nat.lt_of_lt_of_le h hNL), RatioStep.co_lmap K _ N 0 k h, Nat.zero_add, if_pos h]
    lib_ring
  | inr h =>
    rw [RatioStep.co_lmap_ge K _ N 0 k h]
    cases Nat.lt_or_ge k L with
    | inl hL =>
      have hn : ¬ k < N := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le e h)
      rw [RatioStep.co_lmap K _ L 0 k hL, Nat.zero_add, if_neg hn]; lib_ring
    | inr hL => rw [RatioStep.co_lmap_ge K _ L 0 k hL]

/-- **lower bound of one MK step by a finite list**: for X ≥ 0 of length M + 2 and N ≤ M + 2,
  mk(first N coefficients, as a list of length N = M0 + 2) ≤ mk X coefficientwise -/
theorem mk_head_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (M M0 : Nat) (hX : X.length = M + 2)
    (hXn : ∀ k, O.le K.zero (co K X k)) (hN : M0 + 2 ≤ M + 2) (n : Nat) :
    O.le (co K (FlowStep.mk K O F (lmap (fun j => co K X j) 0 (M0 + 2)) M0) n) (co K (FlowStep.mk K O F X M) n) := by
  have e := MkExt.mk_ext K O F (HeatTrunc.trL K X (M0 + 2) (M + 2)) (lmap (fun j => co K X j) 0 (M0 + 2)) M M0
    (HeatTrunc.len_trL K X (M0 + 2) (M + 2)) (WilsonGood.len_lmap _ 0 (M0 + 2)) (co_trL_lmap K X (M0 + 2) (M + 2) hN) n
  rw [← e]
  exact (HeatTrunc.mk_trL_le K O F h1 h10 X M (M0 + 2) hX hXn n).2
/-- **head cross inequality from bounds**: lo ≤ Y_n, Y_{n+1} ≤ up (M′ ≥ 0) and up·M′_n ≤ lo·M′_{n+1} give
  Y_{n+1}M′_n ≤ Y_n M′_{n+1} -/
theorem cross_of_bounds (y0 y1 m0 m1 lo up : R) (hm0 : O.le K.zero m0) (hm1 : O.le K.zero m1)
    (hlo : O.le lo y0) (hup : O.le y1 up) (hchk : O.le (K.mul up m0) (K.mul lo m1)) :
    O.le (K.mul y1 m0) (K.mul y0 m1) :=
  O.le_trans _ _ _ (O.mul_le_mul_right _ _ m0 hup hm0) (O.le_trans _ _ _ hchk (O.mul_le_mul_right _ _ m1 hlo hm1))

/-- **lower chain**: G ≤ Rf coefficientwise (G ≥ 0, both of length M + 2) and N0 + 2 ≤ M + 2 give
  mk(first N0 + 2 coefficients of G) ≤ mk(Rf) coefficientwise -/
theorem lower_chain (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (G Rf : List R) (M M0 : Nat)
    (hG : G.length = M + 2) (hR : Rf.length = M + 2) (hGn : ∀ k, O.le K.zero (co K G k))
    (hGR : ∀ k, O.le (co K G k) (co K Rf k)) (hN : M0 + 2 ≤ M + 2) (n : Nat) :
    O.le (co K (FlowStep.mk K O F (lmap (fun j => co K G j) 0 (M0 + 2)) M0) n) (co K (FlowStep.mk K O F Rf M) n) :=
  O.le_trans _ _ _ (mk_head_le K O F h1 h10 G M M0 hG hGn hN n) (HeatTrunc.mk_mono K O F h1 h10 G Rf M hG hR hGn hGR n).2

end HeadBound

#print axioms HeadBound.co_trL_lmap
#print axioms HeadBound.mk_head_le
#print axioms HeadBound.cross_of_bounds
#print axioms HeadBound.lower_chain
