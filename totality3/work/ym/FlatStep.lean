/-
  ym/FlatStep — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 17): the step condition of ym/PathShift for the transfer
  kernel of a lattice slice, with a cost which does not depend on the configurations.
  A configuration assigns a unit quaternion to every link; the kernel is V(x,y) = ex(a Σ_l re x_l y_l* + b (U(x) + U(y))), U the sum of the
  plaquettes re x_1 x_2 x_3* x_4* over a list; ex is an exponential function (additive to multiplicative, monotone, nonnegative).
    pl_move   a plaquette moved to both sides loses at most 20 t²
    act       the whole exponent loses at most a |L| 2τ + b |P| 40 t², |L| links, |P| plaquettes, τ the bound of 1 − re g_l h_l*
    step      **ex(−cost) V(x,y)² ≤ V(x g, y h) V(x g*, y h*)** for displacements g, h of size t which commute link by link
  The number of links and plaquettes enters the exponent, so t² must be of the order of the inverse of b |P| times the number of steps:
  polynomial in the side for the few flat directions, but not usable for all links at once.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.PlaqMove

namespace FlatStep

open YMChain QBinom UVRec TwistGap SheetSum RectStokes GaussSum CellLoss PathShift PlaqMove
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem dp_qc (t : R) (g : H4 R) (h : Dp K O t g) : Dp K O t (qc K g) where
  un := by
    rw [qn_qc]
    exact h.un
  re := h.re
  ve := by
    have e : nr K (qc K g).v = nr K g.v := by
      cases g with | mk a v =>
      cases v
      dsimp only [qc, nr, dot, ng]
      lib_ring
    rw [e]
    exact h.ve

section
variable {A : Type}

/-- the plaquette of four links -/
def pl (x : A → H4 R) (p : A × A × A × A) : R := (qm K (qm K (qm K (x p.1) (x p.2.1)) (qc K (x p.2.2.1))) (qc K (x p.2.2.2))).w
/-- a configuration moved to the right by g -/
def mv (x g : A → H4 R) (l : A) : H4 R := qm K (x l) (g l)
def inv (g : A → H4 R) (l : A) : H4 R := qc K (g l)

theorem one_qm' (q : H4 R) : qm K (qo K) q = q := one_qm K q

variable (rt : Rt K O)

include rt in
theorem pl_move (h1 : O.le K.zero K.one) (t : R) (t0 : O.le K.zero t) (x g : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (dg : ∀ l, Dp K O t (g l)) (p : A × A × A × A) :
    O.le (K.add (K.add (pl K x p) (pl K x p)) (K.neg (K.mul (cN K 20) (K.mul t t)))) (K.add (pl K (mv K x g) p) (pl K (mv K x (inv K g)) p)) := by
  have m := move K O rt h1 t t0 [(qc K (x p.2.2.1), qc K (g p.2.2.2)), (qo K, qc K (g p.2.2.1)), (x p.2.1, g p.2.1), (x p.1, g p.1)] (fun z hz => by
    cases hz with
    | head => exact ⟨by rw [qn_qc]; exact ux _, dp_qc K O t _ (dg _)⟩
    | tail _ hz =>
      cases hz with
      | head => exact ⟨qo1 K, dp_qc K O t _ (dg _)⟩
      | tail _ hz =>
        cases hz with
        | head => exact ⟨ux _, dg _⟩
        | tail _ hz =>
          cases hz with
          | head => exact ⟨ux _, dg _⟩
          | tail _ hz => exact nomatch hz) (qc K (x p.2.2.2)) (by rw [qn_qc]; exact ux _)
  have e0 : qm K (wP K [(qc K (x p.2.2.1), qc K (g p.2.2.2)), (qo K, qc K (g p.2.2.1)), (x p.2.1, g p.2.1), (x p.1, g p.1)]) (qc K (x p.2.2.2)) =
      qm K (qm K (qm K (x p.1) (x p.2.1)) (qc K (x p.2.2.1))) (qc K (x p.2.2.2)) := by
    show qm K (qm K (qm K (qm K (qm K (qo K) (x p.1)) (x p.2.1)) (qo K)) (qc K (x p.2.2.1))) (qc K (x p.2.2.2)) = _
    rw [one_qm, qm_one]
  have ea : qm K (wA K [(qc K (x p.2.2.1), qc K (g p.2.2.2)), (qo K, qc K (g p.2.2.1)), (x p.2.1, g p.2.1), (x p.1, g p.1)]) (qc K (x p.2.2.2)) =
      qm K (qm K (qm K (mv K x g p.1) (mv K x g p.2.1)) (qc K (mv K x g p.2.2.1))) (qc K (mv K x g p.2.2.2)) := by
    show qm K (qm K (qm K (qm K (qm K (qm K (qm K (qm K (qo K) (x p.1)) (g p.1)) (x p.2.1)) (g p.2.1)) (qo K)) (qc K (g p.2.2.1))) (qc K (x p.2.2.1)) |> fun q => qm K q (qc K (g p.2.2.2))) (qc K (x p.2.2.2)) = _
    unfold mv
    rw [one_qm, qm_one, qc_qm, qc_qm]
    repeat rw [qm_assoc]
  have eb : qm K (wB K [(qc K (x p.2.2.1), qc K (g p.2.2.2)), (qo K, qc K (g p.2.2.1)), (x p.2.1, g p.2.1), (x p.1, g p.1)]) (qc K (x p.2.2.2)) =
      qm K (qm K (qm K (mv K x (inv K g) p.1) (mv K x (inv K g) p.2.1)) (qc K (mv K x (inv K g) p.2.2.1))) (qc K (mv K x (inv K g) p.2.2.2)) := by
    show qm K (qm K (qm K (qm K (qm K (qm K (qm K (qm K (qo K) (x p.1)) (qc K (g p.1))) (x p.2.1)) (qc K (g p.2.1))) (qo K)) (qc K (qc K (g p.2.2.1)))) (qc K (x p.2.2.1)) |> fun q => qm K q (qc K (qc K (g p.2.2.2)))) (qc K (x p.2.2.2)) = _
    unfold mv inv
    rw [one_qm, qm_one, qc_qm, qc_qm]
    repeat rw [qm_assoc]
  rw [e0, ea, eb] at m
  exact m

/-! ## the action -/

/-- the temporal part and the spatial part -/
def tp (L : List A) (x y : A → H4 R) : R := sm K (fun l => StepCost.S K (x l) (y l)) L
def up (P : List (A × A × A × A)) (x : A → H4 R) : R := sm K (pl K x) P

theorem sm_ct {B : Type} (c : R) : ∀ l : List B, sm K (fun _ => c) l = K.mul (cN K l.length) c
  | [] => by
    show K.zero = K.mul K.zero c
    lib_ring
  | b :: l => by
    show K.add c (sm K (fun _ => c) l) = K.mul (K.add K.one (cN K l.length)) c
    rw [sm_ct c l]
    lib_ring

include rt in
theorem up_move (h1 : O.le K.zero K.one) (t : R) (t0 : O.le K.zero t) (P : List (A × A × A × A)) (x g : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (dg : ∀ l, Dp K O t (g l)) :
    O.le (K.add (K.add (up K P x) (up K P x)) (K.neg (K.mul (cN K P.length) (K.mul (cN K 20) (K.mul t t))))) (K.add (up K P (mv K x g)) (up K P (mv K x (inv K g)))) := by
  have m := sm_mo K O _ _ P (fun p _ => pl_move K O rt h1 t t0 x g ux dg p)
  rw [sm_ad, sm_ad, sm_ad, sm_ct] at m
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.le_refl K.zero) ?_) m
  show K.add (K.add (K.add (up K P x) (up K P x)) (K.mul (cN K P.length) (K.neg (K.mul (cN K 20) (K.mul t t)))))
    (K.neg (K.add (K.add (up K P x) (up K P x)) (K.neg (K.mul (cN K P.length) (K.mul (cN K 20) (K.mul t t)))))) = K.zero
  generalize up K P x = u
  generalize K.mul (cN K 20) (K.mul t t) = w
  generalize cN K P.length = n
  lib_ring

theorem tp_move (h1 : O.le K.zero K.one) (τ : R) (L : List A) (x y g h : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (uy : ∀ l, qn K (y l) = K.one)
    (ug : ∀ l, qn K (g l) = K.one) (uh : ∀ l, qn K (h l) = K.one) (cm : ∀ l, qm K (g l) (qc K (h l)) = qm K (qc K (h l)) (g l))
    (ht : ∀ l, O.le (K.add K.one (K.neg (qm K (g l) (qc K (h l))).w)) τ) :
    O.le (K.add (K.add (tp K L x y) (tp K L x y)) (K.neg (K.mul (cN K L.length) (K.add τ τ)))) (K.add (tp K L (mv K x g) (mv K y h)) (tp K L (mv K x (inv K g)) (mv K y (inv K h)))) := by
  have m := StepCost.many K O h1 x y g h ux uy ug uh cm L
  have b := sm_mo K O (fun l => K.add (K.add K.one (K.neg (qm K (g l) (qc K (h l))).w)) (K.add K.one (K.neg (qm K (g l) (qc K (h l))).w))) (fun _ => K.add τ τ) L (fun l _ => by
    have e := to_sub K O _ _ (ht l)
    refine of_cert K O _ _ _ (nn_add K O _ _ e e) ?_
    generalize (qm K (g l) (qc K (h l))).w = z
    lib_ring)
  rw [sm_ct] at b
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (to_sub K O _ _ b) ?_) m
  show K.add (K.add (K.add (tp K L x y) (tp K L x y)) (K.neg (sm K _ L))) (K.neg (K.add (K.add (tp K L x y) (tp K L x y)) (K.neg (K.mul (cN K L.length) (K.add τ τ))))) = _
  generalize tp K L x y = u
  generalize K.mul (cN K L.length) (K.add τ τ) = w
  lib_ring

/-- the exponent of the kernel -/
def ac (a b : R) (L : List A) (P : List (A × A × A × A)) (x y : A → H4 R) : R := K.add (K.mul a (tp K L x y)) (K.mul b (K.add (up K P x) (up K P y)))
/-- the cost -/
def cs (a b τ t : R) (n m : Nat) : R := K.add (K.mul a (K.mul (cN K n) (K.add τ τ))) (K.mul b (K.mul (cN K m) (K.mul (cN K 20) (K.add (K.mul t t) (K.mul t t)))))

/-- an exponential function -/
structure Ex (ex : R → R) : Prop where
  ad : ∀ x y, ex (K.add x y) = K.mul (ex x) (ex y)
  mo : ∀ x y, O.le x y → O.le (ex x) (ex y)

variable (a b : R) (a0 : O.le K.zero a) (b0 : O.le K.zero b) (L : List A) (P : List (A × A × A × A))

include rt a0 b0 in
theorem act (h1 : O.le K.zero K.one) (t τ : R) (t0 : O.le K.zero t) (x y g h : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (uy : ∀ l, qn K (y l) = K.one)
    (dg : ∀ l, Dp K O t (g l)) (dh : ∀ l, Dp K O t (h l)) (cm : ∀ l, qm K (g l) (qc K (h l)) = qm K (qc K (h l)) (g l))
    (ht : ∀ l, O.le (K.add K.one (K.neg (qm K (g l) (qc K (h l))).w)) τ) :
    O.le (K.add (K.neg (cs K a b τ t L.length P.length)) (K.add (ac K a b L P x y) (ac K a b L P x y)))
      (K.add (ac K a b L P (mv K x g) (mv K y h)) (ac K a b L P (mv K x (inv K g)) (mv K y (inv K h)))) := by
  have m1 := O.mul_nonneg _ _ a0 (to_sub K O _ _ (tp_move K O h1 τ L x y g h ux uy (fun l => (dg l).un) (fun l => (dh l).un) cm ht))
  have m2 := O.mul_nonneg _ _ b0 (nn_add K O _ _ (to_sub K O _ _ (up_move K O rt h1 t t0 P x g ux dg)) (to_sub K O _ _ (up_move K O rt h1 t t0 P y h uy dh)))
  refine of_cert K O _ _ _ (nn_add K O _ _ m1 m2) ?_
  unfold ac cs
  generalize tp K L x y = z1
  generalize tp K L (mv K x g) (mv K y h) = z2
  generalize tp K L (mv K x (inv K g)) (mv K y (inv K h)) = z3
  generalize up K P x = u1
  generalize up K P y = u2
  generalize up K P (mv K x g) = u3
  generalize up K P (mv K y h) = u4
  generalize up K P (mv K x (inv K g)) = u5
  generalize up K P (mv K y (inv K h)) = u6
  generalize cN K L.length = n
  generalize cN K P.length = m
  generalize cN K 20 = c
  lib_ring

include rt a0 b0 in
/-- **the step condition** -/
theorem step (ex : R → R) (E : Ex K O ex) (h1 : O.le K.zero K.one) (t τ : R) (t0 : O.le K.zero t) (x y g h : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (uy : ∀ l, qn K (y l) = K.one)
    (dg : ∀ l, Dp K O t (g l)) (dh : ∀ l, Dp K O t (h l)) (cm : ∀ l, qm K (g l) (qc K (h l)) = qm K (qc K (h l)) (g l))
    (ht : ∀ l, O.le (K.add K.one (K.neg (qm K (g l) (qc K (h l))).w)) τ) :
    O.le (K.mul (ex (K.neg (cs K a b τ t L.length P.length))) (K.mul (ex (ac K a b L P x y)) (ex (ac K a b L P x y))))
      (K.mul (ex (ac K a b L P (mv K x g) (mv K y h))) (ex (ac K a b L P (mv K x (inv K g)) (mv K y (inv K h))))) := by
  have m := E.mo _ _ (act K O rt a b a0 b0 L P h1 t τ t0 x y g h ux uy dg dh cm ht)
  rw [E.ad, E.ad, E.ad] at m
  exact m

end

end FlatStep

#print axioms FlatStep.pl_move
#print axioms FlatStep.up_move
#print axioms FlatStep.act
#print axioms FlatStep.step
