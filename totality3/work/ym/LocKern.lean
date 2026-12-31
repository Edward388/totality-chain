/-
  ym/LocKern — T45, CL1-b3 (Band0, region of BandP, step 47m-12p): a kernel of small steps seen from one base.
  The exchange of ym/ExchNum asks that all points of the paths are near the base at every time.  Here the kernel itself is cut at distance c from the base,
  so that this holds without a count of the steps, and for the paths of at most M steps from a cell nothing is changed.
    pw_loc   if V and V' agree on the sets P_t and V keeps the paths in them for t < M, then V^n(y, ·) = V'^n(y, ·) for y in P_t and t + n < M
    pw_col   a point which no step reaches ends no path
    nrb      the test that all links of a point are within c of the base
    cu       **the kernel cut at distance c satisfies the condition ExchUni.Cu with sets which contain all points**
    ends     a path of the cut kernel ends at a point near the base or has weight 0
  Lean 4 core only, no axioms.
-/
import ym.NearStep
import ym.ExchNum

namespace LocKern

section
open YMChain UVRec GaussSum CellLoss GroupMv PairCube CubeMono PolyInv
variable {R : Type} (K : DetChain.CRing R) {A : Type} (w : A → R) (l : List A)

/-- **the paths of few steps** -/
theorem pw_loc (V V' : A → A → R) (P : Nat → A → Prop) (M : Nat) (h : ∀ t x y, t < M → P t x → V x y = V' x y ∧ (V x y = K.zero ∨ P (t + 1) y)) :
    ∀ n t y z, t + n < M → P t y → pow K w V l n y z = pow K w V' l n y z
  | 0, t, y, z, ht, p => (h t y z ht p).1
  | n + 1, t, y, z, ht, p => by
    rw [PowSym.pow_s, PowSym.pow_s]
    refine I_cg K w l _ _ (fun x => ?_)
    have t1 : t < M := Nat.lt_of_le_of_lt (Nat.le_add_right t (n + 1)) ht
    obtain ⟨e, r⟩ := h t y x t1 p
    cases r with
    | inl r =>
      rw [← e, r]
      generalize pow K w V l n x z = a
      generalize pow K w V' l n x z = b
      lib_ring
    | inr r =>
      have g : t + 1 + n < M := Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.succ_add t n)) ht
      rw [e, pw_loc V V' P M h n (t + 1) x z g r]

/-- **a point which is not reached** -/
theorem pw_col (V : A → A → R) (z : A) (h : ∀ x, V x z = K.zero) : ∀ n x, pow K w V l n x z = K.zero
  | 0, x => h x
  | n + 1, x => by
    rw [PowSym.pow_s]
    refine CutOw.I_z K w l _ (fun u => ?_)
    rw [pw_col V z h n u]
    generalize V x u = a
    lib_ring
end

section
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn qm qc)
open SheetSum (qo)
open GaussSum CellLoss
open PlaqMove (Nb)
open SliceGp (Cf vl vl_un)
open EnBase (Cp E0 pt)
open PtVec (Nr En)
open GaugeNear (di)
open ExpGain (ex)

/-- a test on the first n numbers -/
def al (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => match f n with
    | true => al f n
    | false => false
theorem al_t (f : Nat → Bool) : ∀ n, al f n = true → ∀ i, i < n → f i = true
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, e, i, h => by
    unfold al at e
    cases q : f n with
    | false =>
      rw [q] at e
      exact Bool.noConfusion e
    | true =>
      rw [q] at e
      cases Nat.lt_or_ge i n with
      | inl g => exact al_t f n e i g
      | inr g =>
        have k : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
        rw [k]
        exact q
theorem al_i (f : Nat → Bool) : ∀ n, (∀ i, i < n → f i = true) → al f n = true
  | 0, _ => rfl
  | n + 1, h => by
    unfold al
    rw [h n (Nat.lt_succ_self n)]
    exact al_i f n (fun i hi => h i (Nat.lt_succ_of_lt hi))

variable (nl m : Nat) (te : Q → Q → Bool) (t1 : ∀ x y, te x y = true → ratO.le x y) (t2 : ∀ x y, ratO.le x y → te x y = true)

/-- all links of x are within c of (1, B) -/
structure Ne (c : Q) (B : Cf ratR nl) (x : Cp nl m) : Prop where
  h : ∀ v, v < m → ratO.le (qn ratR (di ratR (vl ratR m x.1 v) (qo ratR))) (ratR.mul c c)
  g : ∀ l, l < nl → ratO.le (qn ratR (di ratR (vl ratR nl x.2 l) (vl ratR nl B l))) (ratR.mul c c)

/-- the test for it -/
def nrb (c : Q) (B : Cf ratR nl) (x : Cp nl m) : Bool :=
  match al (fun v => te (qn ratR (di ratR (vl ratR m x.1 v) (qo ratR))) (ratR.mul c c)) m with
  | true => al (fun l => te (qn ratR (di ratR (vl ratR nl x.2 l) (vl ratR nl B l))) (ratR.mul c c)) nl
  | false => false

include t1 in
theorem nrb_t (c : Q) (B : Cf ratR nl) (x : Cp nl m) (e : nrb nl m te c B x = true) : Ne nl m c B x := by
  unfold nrb at e
  cases q : al (fun v => te (qn ratR (di ratR (vl ratR m x.1 v) (qo ratR))) (ratR.mul c c)) m with
  | false =>
    rw [q] at e
    exact Bool.noConfusion e
  | true =>
    rw [q] at e
    exact ⟨fun v hv => t1 _ _ (al_t _ m q v hv), fun l hl => t1 _ _ (al_t _ nl e l hl)⟩
include t2 in
theorem nrb_i (c : Q) (B : Cf ratR nl) (x : Cp nl m) (e : Ne nl m c B x) : nrb nl m te c B x = true := by
  unfold nrb
  rw [al_i _ m (fun v hv => t2 _ _ (e.h v hv))]
  exact al_i _ nl (fun l hl => t2 _ _ (e.g l hl))

/-- **near links are small in the coordinates over the base** -/
theorem ne_nr (c : Q) (c0 : ratO.le ratR.zero c) (B : Cf ratR nl) (x : Cp nl m) (h : Ne nl m c B x) : Nr ratR ratO nl m c (pt nl m B x) := by
  have oo : qn ratR (di ratR (qo ratR) (qo ratR)) = ratR.zero := by
    dsimp only [di, qn, SheetSum.qa, SheetSum.qg, qo, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
    lib_ring
  have hh : ∀ v, ratO.le (qn ratR (di ratR (vl ratR m x.1 v) (qo ratR))) (ratR.mul c c) := fun v => by
    cases Nat.lt_or_ge v m with
    | inl g => exact h.h v g
    | inr g =>
      rw [EnBase.vl_out m x.1 v g, oo]
      exact ratO.mul_nonneg _ _ c0 c0
  have hg : ∀ l, ratO.le (qn ratR (di ratR (vl ratR nl x.2 l) (vl ratR nl B l))) (ratR.mul c c) := fun l => by
    cases Nat.lt_or_ge l nl with
    | inl g => exact h.g l g
    | inr g =>
      rw [EnBase.vl_out nl x.2 l g, EnBase.vl_out nl B l g, oo]
      exact ratO.mul_nonneg _ _ c0 c0
  refine ⟨EnBase.ot nl m B x, fun v => ⟨vl_un ratR m x.1 v, c0, hh v⟩, fun l => ⟨(EnBase.un nl m B x).g l, c0, ?_⟩⟩
  have uB : qn ratR (qc ratR (vl ratR nl B l)) = ratR.one := (RectStokes.qn_qc ratR _).trans (vl_un ratR nl B l)
  have e := NearStep.di_l ratR (qc ratR (vl ratR nl B l)) (vl ratR nl x.2 l) (vl ratR nl B l) uB
  rw [RectStokes.inv_l ratR (vl ratR nl B l) (vl_un ratR nl B l)] at e
  show ratO.le (qn ratR (di ratR (qm ratR (qc ratR (vl ratR nl B l)) (vl ratR nl x.2 l)) (qo ratR))) _
  rw [e]
  exact hg l

/-- the kernel cut at distance c from the base -/
def Vb (V : Cp nl m → Cp nl m → Q) (c : Q) (B : Cf ratR nl) (x y : Cp nl m) : Q :=
  match nrb nl m te c B x with
  | true => match nrb nl m te c B y with
    | true => V x y
    | false => ratR.zero
  | false => ratR.zero

theorem vb_c (V : Cp nl m → Cp nl m → Q) (c : Q) (B : Cf ratR nl) (x y : Cp nl m) :
    Vb nl m te V c B x y = ratR.zero ∨ ((nrb nl m te c B x = true ∧ nrb nl m te c B y = true) ∧ Vb nl m te V c B x y = V x y) := by
  unfold Vb
  cases nrb nl m te c B x with
  | false => exact Or.inl rfl
  | true =>
    cases nrb nl m te c B y with
    | false => exact Or.inl rfl
    | true => exact Or.inr ⟨⟨rfl, rfl⟩, rfl⟩

theorem vb_nn (V : Cp nl m → Cp nl m → Q) (V0 : ∀ x y, ratO.le ratR.zero (V x y)) (c : Q) (B : Cf ratR nl) (x y : Cp nl m) : ratO.le ratR.zero (Vb nl m te V c B x y) := by
  cases vb_c nl m te V c B x y with
  | inl e =>
    rw [e]
    exact ratO.le_refl _
  | inr e =>
    rw [e.2]
    exact V0 x y

include t2 in
/-- at near points nothing is cut -/
theorem vb_e (V : Cp nl m → Cp nl m → Q) (c : Q) (B : Cf ratR nl) (x y : Cp nl m) (hx : Ne nl m c B x) (hy : Ne nl m c B y) : Vb nl m te V c B x y = V x y := by
  unfold Vb
  rw [nrb_i nl m te t2 c B x hx, nrb_i nl m te t2 c B y hy]

include t1 in
/-- **the end of a path is near the base** -/
theorem ends (V : Cp nl m → Cp nl m → Q) (c : Q) (B : Cf ratR nl) (w : Cp nl m → Q) (l : List (Cp nl m)) (n : Nat) (y z : Cp nl m) :
    pow ratR w (Vb nl m te V c B) l n y z = ratR.zero ∨ Ne nl m c B z := by
  cases q : nrb nl m te c B z with
  | true => exact Or.inr (nrb_t nl m te t1 c B z q)
  | false =>
    refine Or.inl (pw_col ratR w l _ z (fun x => ?_) n y)
    unfold Vb
    rw [q]
    cases nrb nl m te c B x <;> rfl

variable (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)

include t1 in
/-- **the condition of the exchange** -/
theorem cu (V : Cp nl m → Cp nl m → Q) (Ma : Q) (Kt : Nat) (hV : ∀ x y, V x y = ratR.zero ∨ V x y = ex Kt (ratR.add Ma (ratR.neg (E0 nl m a b n s t L P Tr x y))))
    (c : Q) (c0 : ratO.le ratR.zero c) (B : Cf ratR nl) (hB : ∀ i, i ∈ Tr → vl ratR nl B i = qo ratR) :
    ExchUni.Cu nl m (vl ratR nl B) a b n s t L P Tr (pt nl m B) c Ma Kt (Vb nl m te V c B) (fun _ _ => True) := fun _ x y _ => by
  cases vb_c nl m te V c B x y with
  | inl e => exact Or.inl e
  | inr e =>
    cases hV x y with
    | inl g => exact Or.inl (e.2.trans g)
    | inr g =>
      refine Or.inr ⟨⟨ne_nr nl m c c0 B x (nrb_t nl m te t1 c B x e.1.1), ne_nr nl m c c0 B y (nrb_t nl m te t1 c B y e.1.2)⟩, ?_⟩
      rw [EnBase.en_eq nl m a b n s t L P Tr B hB x y]
      exact e.2.trans g
end

end LocKern
#print axioms LocKern.pw_loc
#print axioms LocKern.pw_col
#print axioms LocKern.al_t
#print axioms LocKern.al_i
#print axioms LocKern.nrb_t
#print axioms LocKern.nrb_i
#print axioms LocKern.ne_nr
#print axioms LocKern.vb_c
#print axioms LocKern.vb_nn
#print axioms LocKern.vb_e
#print axioms LocKern.ends
#print axioms LocKern.cu
