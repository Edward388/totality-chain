/-
  ym/MkExt — T45, G78g route (B): one MK step depends only on the coefficient function of the list, not on its
  length (trailing zeros do not matter). dot, cgc and the coefficients of FlowStep.Ysq / FlowStep.mk agree for two
  lists with the same coefficients (FlowBridge.dot_split with an empty second summand). Lean 4 core only, no axioms.
-/
import ym.FlowBridge
import ym.HeatSecondStep
import ym.FlowRatio

namespace MkExt

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem co_nil (k : Nat) : co K ([] : List R) k = K.zero := rfl

/-- dot depends only on the coefficients -/
theorem dot_co_ext (f : Nat → R) (m : Nat) (a a' : List R) (h : ∀ k, co K a k = co K a' k) :
    dot K m a f = dot K m a' f := by
  have s := FlowBridge.dot_split K f (a.length + a'.length) a a' [] m (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    (Nat.zero_le _) (fun k => by rw [h k, co_nil K k]; lib_ring)
  rw [s]
  show K.add (dot K m a' f) K.zero = _
  lib_ring

/-- cgc depends only on the coefficients of both lists -/
theorem cgc_ext (a a' b b' : List R) (ha : ∀ k, co K a k = co K a' k) (hb : ∀ k, co K b k = co K b' k) (n : Nat) :
    cgc K a b n = cgc K a' b' n := by
  unfold cgc
  rw [dot_co_ext K _ 0 a a' ha]
  exact FlowBridge.dot_congr K _ _ (fun j => dot_co_ext K _ 0 b b' hb) 0 a'

/-- **one MK step depends only on the coefficients**: lists X, X′ with the same coefficients (lengths M + 2, M′ + 2)
  give the same coefficients after the MK step -/
theorem mk_ext (X X' : List R) (M M' : Nat) (hX : X.length = M + 2) (hX' : X'.length = M' + 2)
    (h : ∀ k, co K X k = co K X' k) (n : Nat) :
    co K (FlowStep.mk K O F X M) n = co K (FlowStep.mk K O F X' M') n := by
  have p : ∀ t, co K (L1Full.prodL K X M) t = co K (L1Full.prodL K X' M') t := fun t => by
    rw [L1Full.co_prodL K X M hX, L1Full.co_prodL K X' M' hX']
    exact cgc_ext K X X' X X' h h t
  have lP : (L1Full.prodL K X M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K X M
  have lP' : (L1Full.prodL K X' M').length = 2 * M' + 1 + 2 := HeatSecondStep.len_prodL K X' M'
  have y : co K (FlowStep.Ysq K X M) n = co K (FlowStep.Ysq K X' M') n := by
    unfold FlowStep.Ysq
    rw [L1Full.co_prodL K _ (2 * M + 1) lP, L1Full.co_prodL K _ (2 * M' + 1) lP']
    exact cgc_ext K _ _ _ _ p p n
  unfold FlowStep.mk
  rw [RatioStep.co_decM K O F _ 0 n, RatioStep.co_decM K O F _ 0 n]
  rw [y]

theorem len_scale (s : R) : ∀ a : List R, (Projective.scaleL K s a).length = a.length
  | [] => rfl
  | _ :: a => by show (Projective.scaleL K s a).length + 1 = a.length + 1; rw [len_scale s a]

/-- **one MK step is homogeneous of degree 16**: co (mk (s·X)) n = (s⁴)⁴·co (mk X) n -/
theorem mk_scale (s : R) (X : List R) (M : Nat) (hX : X.length = M + 2) (n : Nat) :
    co K (FlowStep.mk K O F (Projective.scaleL K s X) M) n
      = K.mul (pwR K (pwR K s 4) 4) (co K (FlowStep.mk K O F X M) n) := by
  have hsX : (Projective.scaleL K s X).length = M + 2 := by rw [len_scale K s X]; exact hX
  have p : ∀ t, co K (L1Full.prodL K (Projective.scaleL K s X) M) t
      = co K (Projective.scaleL K (K.mul s s) (L1Full.prodL K X M)) t := fun t => by
    rw [FlowRatio.co_scale K, L1Full.co_prodL K _ M hsX, L1Full.co_prodL K X M hX, Projective.cgc_scale K]
  have lP : (L1Full.prodL K (Projective.scaleL K s X) M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K _ M
  have lP0 : (L1Full.prodL K X M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K X M
  have y : co K (FlowStep.Ysq K (Projective.scaleL K s X) M) n
      = K.mul (K.mul (K.mul s s) (K.mul s s)) (co K (FlowStep.Ysq K X M) n) := by
    unfold FlowStep.Ysq
    rw [L1Full.co_prodL K _ (2 * M + 1) lP, L1Full.co_prodL K _ (2 * M + 1) lP0,
      cgc_ext K _ _ _ _ p p n, Projective.cgc_scale K]
  unfold FlowStep.mk
  rw [RatioStep.co_decM K O F _ 0 n, RatioStep.co_decM K O F _ 0 n]
  rw [y, GKS2.pwR_mul K, show K.mul (K.mul s s) (K.mul s s) = pwR K s 4 by show _ = K.mul (K.mul (K.mul (K.mul K.one s) s) s) s; lib_ring]
  lib_ring

/-- the two products depend only on the coefficients -/
theorem ysq_ext (X X' : List R) (M M' : Nat) (hX : X.length = M + 2) (hX' : X'.length = M' + 2)
    (h : ∀ k, co K X k = co K X' k) (n : Nat) :
    co K (FlowStep.Ysq K X M) n = co K (FlowStep.Ysq K X' M') n := by
  have p : ∀ t, co K (L1Full.prodL K X M) t = co K (L1Full.prodL K X' M') t := fun t => by
    rw [L1Full.co_prodL K X M hX, L1Full.co_prodL K X' M' hX']
    exact cgc_ext K X X' X X' h h t
  have lP : (L1Full.prodL K X M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K X M
  have lP' : (L1Full.prodL K X' M').length = 2 * M' + 1 + 2 := HeatSecondStep.len_prodL K X' M'
  unfold FlowStep.Ysq
  rw [L1Full.co_prodL K _ (2 * M + 1) lP, L1Full.co_prodL K _ (2 * M' + 1) lP']
  exact cgc_ext K _ _ _ _ p p n

end MkExt

#print axioms MkExt.dot_co_ext
#print axioms MkExt.cgc_ext
#print axioms MkExt.mk_ext
#print axioms MkExt.len_scale
#print axioms MkExt.mk_scale
#print axioms MkExt.ysq_ext
