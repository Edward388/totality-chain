/-
  ym/SliceGp — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 24-6): the configurations of a lattice slice as a group in
  the sense of ym/GroupMv, with the action of ym/FlatStep.
  A configuration of n links is a finite product of unit quaternions (a nested pair, not a function, so that no extensionality is used).
    unG, prG, cfG   the group of unit quaternions, of a product, of the configurations
    vl_mu, vl_iv    the value at a link of a product and of an inverse
    ax              the action a Σ re x_l y_l* + b (U(x) + U(y)) of two configurations
    s2_le           the second difference of ax is at most the cost of ym/FlatStep for displacements of size t which commute link by link
  With ym/GroupMv this gives the moves for the kernel ex(ax) of a slice.  The invariance of the finite weighted sum is a hypothesis there;
  for the Haar measure it holds in the limit only, a step which is not done here.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.GroupMv

namespace SliceGp

open YMChain QBinom UVRec TwistGap SheetSum RectStokes GaussSum CellLoss PathShift PlaqMove FlatStep GroupMv
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R)

/-- the unit quaternions -/
def Un : Type := {q : H4 R // qn K q = K.one}

theorem un_ext (a b : Un K) (h : a.1 = b.1) : a = b := by
  cases a with | mk a ha =>
  cases b with | mk b hb =>
  cases (h : a = b)
  rfl

theorem qc_o : qc K (qo K) = qo K := by
  apply h4_ext <;>
  · dsimp only [qc, qo, ng]
    try lib_ring

/-- **the group of unit quaternions** -/
def unG : Gp (Un K) where
  mu := fun a b => ⟨qm K a.1 b.1, un_mul K _ _ a.2 b.2⟩
  iv := fun a => ⟨qc K a.1, by rw [qn_qc]; exact a.2⟩
  on := ⟨qo K, qo1 K⟩
  mu1 := fun a => un_ext K _ _ (qm_one K a.1)
  iv1 := un_ext K _ _ (qc_o K)
  can := fun y z => un_ext K _ _ (by
    show qm K y.1 (qm K (qc K y.1) z.1) = z.1
    rw [← qm_assoc, inv_r K _ y.2, one_qm])
  rev := fun y z => un_ext K _ _ (by
    show qm K z.1 (qc K (qm K (qc K y.1) z.1)) = y.1
    rw [qc_qm, TorusComb.qcc, ← qm_assoc, inv_r K _ z.2, one_qm])

/-- the product of two groups -/
def prG {A B : Type} (G : Gp A) (H : Gp B) : Gp (A × B) where
  mu := fun p q => (G.mu p.1 q.1, H.mu p.2 q.2)
  iv := fun p => (G.iv p.1, H.iv p.2)
  on := (G.on, H.on)
  mu1 := fun p => by rw [G.mu1, H.mu1]
  iv1 := by rw [G.iv1, H.iv1]
  can := fun p q => by rw [G.can, H.can]
  rev := fun p q => by rw [G.rev, H.rev]

/-- the configurations of n links -/
def Cf : Nat → Type
  | 0 => Unit
  | n + 1 => Un K × Cf n

/-- **the group of the configurations** -/
def cfG : (n : Nat) → Gp (Cf K n)
  | 0 => ⟨fun _ _ => (), fun _ => (), (), fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | n + 1 => prG (unG K) (cfG n)

/-- the value at the link i, 1 beyond the last link -/
def vl : (n : Nat) → Cf K n → Nat → H4 R
  | 0, _, _ => qo K
  | _ + 1, x, 0 => x.1.1
  | n + 1, x, i + 1 => vl n x.2 i

theorem vl_un : ∀ n (x : Cf K n) i, qn K (vl K n x i) = K.one
  | 0, _, _ => qo1 K
  | _ + 1, x, 0 => x.1.2
  | n + 1, x, i + 1 => vl_un n x.2 i

theorem vl_mu : ∀ n (x y : Cf K n) i, vl K n ((cfG K n).mu x y) i = qm K (vl K n x i) (vl K n y i)
  | 0, _, _, _ => (qm_one K (qo K)).symm
  | _ + 1, _, _, 0 => rfl
  | n + 1, x, y, i + 1 => vl_mu n x.2 y.2 i

theorem vl_iv : ∀ n (x : Cf K n) i, vl K n ((cfG K n).iv x) i = qc K (vl K n x i)
  | 0, _, _ => (qc_o K).symm
  | _ + 1, _, 0 => rfl
  | n + 1, x, i + 1 => vl_iv n x.2 i

section
variable (a b : R) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (n : Nat)

/-- **the action of two configurations** -/
def ax (x y : Cf K n) : R := ac K a b L P (vl K n x) (vl K n y)

/-- the action depends on the values only -/
theorem ac_cg {A : Type} (L : List A) (P : List (A × A × A × A)) (x x' y y' : A → H4 R) (hx : ∀ l, x l = x' l) (hy : ∀ l, y l = y' l) : ac K a b L P x y = ac K a b L P x' y' := by
  have p : ∀ z z' : A → H4 R, (∀ l, z l = z' l) → up K P z = up K P z' := fun z z' h => sm_cg K _ _ (fun q => by
    unfold pl
    rw [h, h, h, h]) P
  have t : tp K L x y = tp K L x' y' := sm_cg K _ _ (fun l => by rw [hx, hy]) L
  unfold ac
  rw [p x x' hx, p y y' hy, t]

variable (O : ORing K) (rt : Rt K O) (a0 : O.le K.zero a) (b0 : O.le K.zero b)

include rt a0 b0 in
/-- **the second difference** -/
theorem s2_le (h1 : O.le K.zero K.one) (t τ : R) (t0 : O.le K.zero t) (g h x y : Cf K n)
    (dg : ∀ l, Dp K O t (vl K n g l)) (dh : ∀ l, Dp K O t (vl K n h l)) (cm : ∀ l, qm K (vl K n g l) (qc K (vl K n h l)) = qm K (qc K (vl K n h l)) (vl K n g l))
    (ht : ∀ l, O.le (K.add K.one (K.neg (qm K (vl K n g l) (qc K (vl K n h l))).w)) τ) :
    O.le (s2 K (cfG K n) (ax K a b L P n) g h x y) (cs K a b τ t L.length P.length) := by
  have m := act K O rt a b a0 b0 L P h1 t τ t0 (vl K n x) (vl K n y) (vl K n g) (vl K n h) (vl_un K n x) (vl_un K n y) dg dh cm ht
  have e1 : ax K a b L P n ((cfG K n).mu x g) ((cfG K n).mu y h) = ac K a b L P (mv K (vl K n x) (vl K n g)) (mv K (vl K n y) (vl K n h)) :=
    ac_cg K a b L P _ _ _ _ (vl_mu K n x g) (vl_mu K n y h)
  have e2 : ax K a b L P n ((cfG K n).mu x ((cfG K n).iv g)) ((cfG K n).mu y ((cfG K n).iv h)) = ac K a b L P (mv K (vl K n x) (inv K (vl K n g))) (mv K (vl K n y) (inv K (vl K n h))) :=
    ac_cg K a b L P _ _ _ _ (fun l => by rw [vl_mu, vl_iv]; rfl) (fun l => by rw [vl_mu, vl_iv]; rfl)
  unfold s2
  rw [e1, e2]
  refine of_cert K O _ _ _ (to_sub K O _ _ m) ?_
  have e0 : ax K a b L P n x y = ac K a b L P (vl K n x) (vl K n y) := rfl
  rw [e0]
  generalize ac K a b L P (vl K n x) (vl K n y) = u
  generalize ac K a b L P (mv K (vl K n x) (vl K n g)) (mv K (vl K n y) (vl K n h)) = v
  generalize ac K a b L P (mv K (vl K n x) (inv K (vl K n g))) (mv K (vl K n y) (inv K (vl K n h))) = z
  generalize cs K a b τ t L.length P.length = c
  lib_ring

end

end SliceGp

#print axioms SliceGp.unG
#print axioms SliceGp.cfG
#print axioms SliceGp.vl_mu
#print axioms SliceGp.vl_iv
#print axioms SliceGp.s2_le
