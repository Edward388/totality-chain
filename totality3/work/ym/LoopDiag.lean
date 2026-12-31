/-
  ym/LoopDiag — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14x1): the smoothing of ym/SmoothCov as a sum over paths, and its diagonal.
  An operator on the fields of vectors is given by a list of steps (c, q, l') at every link l: (S A)(l) = Σ c R(q) A(l').
    st_v     one step of the covariant smoothing has this form, with the quaternions q(t)* q(s) for two links t, s of one plaquette
    pw_v     **Sⁿ A (l) is the sum over the lists of n steps, with the products of the coefficients and of the quaternions**
    tr_v     Σ_k e_k · R(q) e_k = 3 − 4 |Im q|² for a unit quaternion q
    diag     **the diagonal of Sⁿ at l, summed over the three components, is 3 Σ c − 4 Σ c |Im q|², the sums over the closed paths at l**
    near     so it differs from its value for the trivial configuration by at most 4 Σ |c| |Im q|²
  The value for the trivial configuration depends only on the paths of n steps at l.  That it is the same in two boxes with sides larger than the length of the paths is not shown here,
  nor a bound of |Im q|² by the plaquettes.  DefClos.FamB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SmoothVec
import ym.LocClose

namespace LoopDiag

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap SheetSum UVRec GaussSum CellLoss CurlVar
open CurlOp (Ab at1 rv ab_add)
open CovShift (rv_sc)
open SmoothCov (v0 sv vs av Bv Av Sv rv_0 rv_sv)

theorem ad_as (a b c : V3 Q) : ad ratR (ad ratR a b) c = ad ratR a (ad ratR b c) := by
  apply v3_ext <;>
  · dsimp only [ad]
    lib_ring
theorem ad_0 (a : V3 Q) : ad ratR v0 a = a := by
  apply v3_ext <;>
  · dsimp only [ad, v0]
    lib_ring
theorem sc_ad (t : Q) (a b : V3 Q) : sc ratR t (ad ratR a b) = ad ratR (sc ratR t a) (sc ratR t b) := by
  apply v3_ext <;>
  · dsimp only [ad, sc]
    lib_ring
theorem sc_sc (s t : Q) (a : V3 Q) : sc ratR s (sc ratR t a) = sc ratR (ratR.mul s t) a := by
  apply v3_ext <;>
  · dsimp only [sc]
    lib_ring
theorem sc_1 (a : V3 Q) : sc ratR ratR.one a = a := by
  apply v3_ext <;>
  · dsimp only [sc]
    lib_ring
theorem sc_v0 (t : Q) : sc ratR t v0 = v0 := by
  apply v3_ext <;>
  · dsimp only [sc, v0]
    lib_ring

section
variable {Lk : Type}

/-- the value of a list of paths -/
def vl (A : Lk → V3 Q) : List (Q × H4 Q × Lk) → V3 Q
  | [] => v0
  | e :: k => ad ratR (sc ratR e.1 (rv e.2.1 (A e.2.2))) (vl A k)

/-- one more step in front of the paths k, and the paths r -/
def ap (c : Q) (q : H4 Q) : List (Q × H4 Q × Lk) → List (Q × H4 Q × Lk) → List (Q × H4 Q × Lk)
  | [], r => r
  | e :: k, r => (ratR.mul c e.1, qm ratR q e.2.1, e.2.2) :: ap c q k r

theorem ap_v (A : Lk → V3 Q) (c : Q) (q : H4 Q) (r : List (Q × H4 Q × Lk)) : ∀ k, vl A (ap c q k r) = ad ratR (sc ratR c (rv q (vl A k))) (vl A r)
  | [] => by
    show vl A r = ad ratR (sc ratR c (rv q v0)) (vl A r)
    rw [rv_0, sc_v0, ad_0]
  | e :: k => by
    show ad ratR (sc ratR (ratR.mul c e.1) (rv (qm ratR q e.2.1) (A e.2.2))) (vl A (ap c q k r)) = ad ratR (sc ratR c (rv q (ad ratR (sc ratR e.1 (rv e.2.1 (A e.2.2))) (vl A k)))) (vl A r)
    rw [ap_v A c q r k, rv_ad, rv_sc, sc_ad, sc_sc, rv_mul, ad_as]

/-- the paths s followed by the paths F at their ends -/
def cp (F : Lk → List (Q × H4 Q × Lk)) : List (Q × H4 Q × Lk) → List (Q × H4 Q × Lk)
  | [] => []
  | e :: s => ap e.1 e.2.1 (F e.2.2) (cp F s)

theorem cp_v (A : Lk → V3 Q) (F : Lk → List (Q × H4 Q × Lk)) : ∀ s, vl A (cp F s) = vl (fun l => vl A (F l)) s
  | [] => rfl
  | e :: s => by
    show vl A (ap e.1 e.2.1 (F e.2.2) (cp F s)) = ad ratR (sc ratR e.1 (rv e.2.1 (vl A (F e.2.2)))) (vl (fun l => vl A (F l)) s)
    rw [ap_v, cp_v A F s]

theorem vl_cg (A A' : Lk → V3 Q) (h : ∀ l, A l = A' l) : ∀ s, vl A s = vl A' s
  | [] => rfl
  | e :: s => by
    show ad ratR (sc ratR e.1 (rv e.2.1 (A e.2.2))) (vl A s) = ad ratR (sc ratR e.1 (rv e.2.1 (A' e.2.2))) (vl A' s)
    rw [h, vl_cg A A' h s]

/-- **the paths of n steps** -/
def pn (st : Lk → List (Q × H4 Q × Lk)) : Nat → Lk → List (Q × H4 Q × Lk)
  | 0, l => [(ratR.one, qo ratR, l)]
  | n + 1, l => cp (pn st n) (st l)

/-- all the quaternions have length 1 -/
def Uq : List (Q × H4 Q × Lk) → Prop
  | [] => True
  | e :: k => qn ratR e.2.1 = ratR.one ∧ Uq k

theorem ap_u (c : Q) (q : H4 Q) (hq : qn ratR q = ratR.one) (r : List (Q × H4 Q × Lk)) (hr : Uq r) : ∀ k, Uq k → Uq (ap c q k r)
  | [], _ => hr
  | e :: k, h => ⟨by
      show qn ratR (qm ratR q e.2.1) = ratR.one
      rw [SheetSum.qn_mul, hq, h.1]
      exact ratR.one_mul _, ap_u c q hq r hr k h.2⟩

theorem cp_u (F : Lk → List (Q × H4 Q × Lk)) (hF : ∀ l, Uq (F l)) : ∀ s, Uq s → Uq (cp F s)
  | [], _ => trivial
  | e :: s, h => ap_u e.1 e.2.1 h.1 _ (cp_u F hF s h.2) _ (hF _)

theorem qn_o : qn ratR (qo ratR) = ratR.one := by
  dsimp only [qn, qo, dot, nr]
  lib_ring

theorem pn_u (st : Lk → List (Q × H4 Q × Lk)) (h : ∀ l, Uq (st l)) : ∀ n l, Uq (pn st n l)
  | 0, _ => ⟨qn_o, trivial⟩
  | n + 1, l => cp_u _ (pn_u st h n) _ (h l)

/-! ## the diagonal -/

/-- the unit vectors -/
def ex : V3 Q := ⟨ratR.one, ratR.zero, ratR.zero⟩
def ey : V3 Q := ⟨ratR.zero, ratR.one, ratR.zero⟩
def ez : V3 Q := ⟨ratR.zero, ratR.zero, ratR.one⟩
/-- the sum over the components -/
def t3 (f : V3 Q → V3 Q) : Q := ratR.add (ratR.add (dot ratR (f ex) ex) (dot ratR (f ey) ey)) (dot ratR (f ez) ez)
/-- 3 x and 4 x -/
def h3 (x : Q) : Q := ratR.add (ratR.add x x) x
def h4 (x : Q) : Q := ratR.add (h3 x) x

/-- **the trace of a rotation** -/
theorem tr_v (q : H4 Q) (h : qn ratR q = ratR.one) : t3 (rv q) = ratR.add (h3 ratR.one) (ratR.neg (h4 (nr ratR q.v))) := by
  have e : t3 (rv q) = ratR.add (h3 (qn ratR q)) (ratR.neg (h4 (nr ratR q.v))) := by
    cases q with | mk q0 qv =>
    cases qv with | mk q1 q2 q3 =>
    dsimp only [t3, h3, h4, ex, ey, ez, rv, qn, qm, qc, nr, dot, cr, ad, sc, ng]
    lib_ring
  rw [e, h]

theorem t3_ad (f g : V3 Q → V3 Q) : t3 (fun v => ad ratR (f v) (g v)) = ratR.add (t3 f) (t3 g) := by
  unfold t3
  rw [SmoothVec.dot_ad, SmoothVec.dot_ad, SmoothVec.dot_ad]
  lib_ring
theorem t3_sc (c : Q) (f : V3 Q → V3 Q) : t3 (fun v => sc ratR c (f v)) = ratR.mul c (t3 f) := by
  have d : ∀ a b : V3 Q, dot ratR (sc ratR c a) b = ratR.mul c (dot ratR a b) := fun a b => by
    dsimp only [dot, sc]
    lib_ring
  unfold t3
  rw [d, d, d]
  lib_ring
theorem t3_0 : t3 (fun _ => v0) = ratR.zero := by
  unfold t3
  rw [SmoothVec.dot_0, SmoothVec.dot_0, SmoothVec.dot_0]
  lib_ring

variable (dq : ∀ a b : Lk, Decidable (a = b))

/-- the sum over the paths which end at l -/
def ce (l : Lk) (f : Q × H4 Q × Lk → Q) : List (Q × H4 Q × Lk) → Q
  | [] => ratR.zero
  | e :: k => ratR.add (at1 dq e.2.2 l (f e)) (ce l f k)

/-- **the diagonal of a sum over paths** -/
theorem diag (l : Lk) : ∀ k, Uq k → t3 (fun v => vl (fun l' => av dq l' l v) k) = ratR.add (h3 (ce dq l (fun e => e.1) k)) (ratR.neg (h4 (ce dq l (fun e => ratR.mul e.1 (nr ratR e.2.1.v)) k)))
  | [], _ => by
    show t3 (fun _ => v0) = ratR.add (h3 ratR.zero) (ratR.neg (h4 ratR.zero))
    rw [t3_0]
    unfold h4 h3
    lib_ring
  | e :: k, h => by
    show t3 (fun v => ad ratR (sc ratR e.1 (rv e.2.1 (av dq e.2.2 l v))) (vl (fun l' => av dq l' l v) k)) = ratR.add (h3 (ratR.add (at1 dq e.2.2 l e.1) (ce dq l (fun e => e.1) k)))
      (ratR.neg (h4 (ratR.add (at1 dq e.2.2 l (ratR.mul e.1 (nr ratR e.2.1.v))) (ce dq l (fun e => ratR.mul e.1 (nr ratR e.2.1.v)) k))))
    rw [t3_ad (fun v => sc ratR e.1 (rv e.2.1 (av dq e.2.2 l v))) (fun v => vl (fun l' => av dq l' l v) k), diag l k h.2, t3_sc e.1 (fun v => rv e.2.1 (av dq e.2.2 l v))]
    generalize ce dq l (fun e => e.1) k = x
    generalize ce dq l (fun e => ratR.mul e.1 (nr ratR e.2.1.v)) k = y
    unfold av at1
    cases dq e.2.2 l with
    | isTrue _ =>
      show ratR.add (ratR.mul e.1 (t3 (rv e.2.1))) _ = ratR.add (h3 (ratR.add e.1 x)) (ratR.neg (h4 (ratR.add (ratR.mul e.1 (nr ratR e.2.1.v)) y)))
      rw [tr_v e.2.1 h.1]
      generalize nr ratR e.2.1.v = z
      generalize e.1 = c
      unfold h4 h3
      lib_ring
    | isFalse _ =>
      show ratR.add (ratR.mul e.1 (t3 (fun _ => rv e.2.1 v0))) _ = ratR.add (h3 (ratR.add ratR.zero x)) (ratR.neg (h4 (ratR.add ratR.zero y)))
      rw [rv_0, t3_0]
      generalize e.1 = c
      unfold h4 h3
      lib_ring

theorem ab_0 : Ab ratR.zero ratR.zero := ⟨R2aAbs.leq ratR ratO _ _ (by lib_ring), R2aAbs.leq ratR ratO _ _ (ratR.zero_add _).symm⟩

theorem ce_b (l : Lk) (f g : Q × H4 Q × Lk → Q) (h : ∀ e, Ab (f e) (g e)) : ∀ k, Ab (ce dq l f k) (ce dq l g k)
  | [] => ab_0
  | e :: k => ab_add _ _ _ _ (by
      unfold at1
      cases dq e.2.2 l with
      | isTrue _ => exact h e
      | isFalse _ => exact ab_0) (ce_b l f g h k)

/-- **the distance from the trivial configuration** -/
theorem near (l : Lk) (k : List (Q × H4 Q × Lk)) (hk : Uq k) (ac : Q → Q) (ha : ∀ c, Ab c (ac c)) :
    Ab (ratR.add (t3 (fun v => vl (fun l' => av dq l' l v) k)) (ratR.neg (h3 (ce dq l (fun e => e.1) k)))) (h4 (ce dq l (fun e => ratR.mul (ac e.1) (nr ratR e.2.1.v)) k)) := by
  have b := ce_b dq l (fun e => ratR.mul e.1 (nr ratR e.2.1.v)) (fun e => ratR.mul (ac e.1) (nr ratR e.2.1.v)) (fun e =>
    CurlOp.ab_mul _ _ _ _ (ha e.1) ⟨R2aAbs.leq ratR ratO _ _ (ratR.add_neg _).symm, nn_add ratR ratO _ _ (SmoothVec.nr_nn _) (SmoothVec.nr_nn _)⟩) k
  rw [diag dq l k hk]
  generalize ce dq l (fun e => e.1) k = x
  generalize ce dq l (fun e => ratR.mul e.1 (nr ratR e.2.1.v)) k = y at b
  generalize ce dq l (fun e => ratR.mul (ac e.1) (nr ratR e.2.1.v)) k = z at b
  have s := ab_add _ _ _ _ (ab_add _ _ _ _ (ab_add _ _ _ _ b b) b) b
  refine ⟨ratO.le_trans _ _ _ s.2 (R2aAbs.leq ratR ratO _ _ ?_), ratO.le_trans _ _ _ s.1 (R2aAbs.leq ratR ratO _ _ ?_)⟩ <;>
  · unfold h4 h3
    lib_ring

/-! ## the smoothing -/

section
variable {P : Type} (ks : P → List (Bool × H4 Q × Lk)) (R : List P) (h : Q)

/-- the coefficient of two signs -/
def cs (a b : Bool) : Q := match a, b with
  | true, true => ratR.neg h
  | true, false => h
  | false, true => h
  | false, false => ratR.neg h

theorem cs_v (a b : Bool) (v : V3 Q) : sc ratR (cs h a b) v = sc ratR (ratR.neg h) (sv a (sv b v)) := by
  cases a <;> cases b <;> first
    | rfl
    | (dsimp only [cs, sv]
       apply v3_ext <;>
       · dsimp only [sc, ng]
         lib_ring)

/-- the steps through a link t of a plaquette -/
def k2 (t : Bool × H4 Q × Lk) : List (Bool × H4 Q × Lk) → List (Q × H4 Q × Lk) → List (Q × H4 Q × Lk)
  | [], r => r
  | s :: k, r => (cs h t.1 s.1, qm ratR (qc ratR t.2.1) s.2.1, s.2.2) :: k2 t k r

theorem k2_v (A : Lk → V3 Q) (t : Bool × H4 Q × Lk) (r : List (Q × H4 Q × Lk)) : ∀ k,
    vl A (k2 h t k r) = ad ratR (sc ratR (ratR.neg h) (sv t.1 (rv (qc ratR t.2.1) (vs (fun s : Bool × H4 Q × Lk => sv s.1 (rv s.2.1 (A s.2.2))) k)))) (vl A r)
  | [] => by
    show vl A r = ad ratR (sc ratR (ratR.neg h) (sv t.1 (rv (qc ratR t.2.1) v0))) (vl A r)
    rw [rv_0, show sv t.1 v0 = v0 from by
      cases t.1 with
      | true => rfl
      | false =>
        show ng ratR v0 = v0
        apply v3_ext <;>
        · dsimp only [ng, v0]
          lib_ring, sc_v0, ad_0]
  | s :: k => by
    show ad ratR (sc ratR (cs h t.1 s.1) (rv (qm ratR (qc ratR t.2.1) s.2.1) (A s.2.2))) (vl A (k2 h t k r)) =
      ad ratR (sc ratR (ratR.neg h) (sv t.1 (rv (qc ratR t.2.1) (ad ratR (sv s.1 (rv s.2.1 (A s.2.2))) (vs _ k))))) (vl A r)
    rw [k2_v A t r k, rv_ad, SmoothVec.ng_ad, sc_ad, cs_v, rv_mul, rv_sv, ad_as]

/-- a choice -/
def pick {T : Type} {a l : Lk} (d : Decidable (a = l)) (x y : T) : T := match d with
  | isTrue _ => x
  | isFalse _ => y

/-- the curl on a list -/
def Cv (A : Lk → V3 Q) (k : List (Bool × H4 Q × Lk)) : V3 Q := vs (fun s : Bool × H4 Q × Lk => sv s.1 (rv s.2.1 (A s.2.2))) k
/-- one term of the adjoint -/
def Dv (l : Lk) (w : V3 Q) (t : Bool × H4 Q × Lk) : V3 Q := av dq t.2.2 l (sv t.1 (rv (qc ratR t.2.1) w))

/-- the steps from l in a plaquette with the list k0 -/
def k1 (l : Lk) (k0 : List (Bool × H4 Q × Lk)) : List (Bool × H4 Q × Lk) → List (Q × H4 Q × Lk) → List (Q × H4 Q × Lk)
  | [], r => r
  | t :: k, r => pick (dq t.2.2 l) (k2 h t k0 (k1 l k0 k r)) (k1 l k0 k r)

theorem k1_s (A : Lk → V3 Q) (l : Lk) (t : Bool × H4 Q × Lk) (k0 : List (Bool × H4 Q × Lk)) (r : List (Q × H4 Q × Lk)) :
    vl A (pick (dq t.2.2 l) (k2 h t k0 r) r) = ad ratR (sc ratR (ratR.neg h) (Dv dq l (Cv A k0) t)) (vl A r) := by
  unfold pick Dv av
  cases dq t.2.2 l with
  | isTrue _ => exact k2_v h A t r k0
  | isFalse _ =>
    show vl A r = ad ratR (sc ratR (ratR.neg h) v0) (vl A r)
    rw [sc_v0, ad_0]

theorem k1_v (A : Lk → V3 Q) (l : Lk) (k0 : List (Bool × H4 Q × Lk)) (r : List (Q × H4 Q × Lk)) : ∀ k, vl A (k1 dq h l k0 k r) =
    ad ratR (sc ratR (ratR.neg h) (vs (Dv dq l (Cv A k0)) k)) (vl A r)
  | [] => by
    show vl A r = ad ratR (sc ratR (ratR.neg h) v0) (vl A r)
    rw [sc_v0, ad_0]
  | t :: k => by
    show vl A (pick (dq t.2.2 l) (k2 h t k0 (k1 dq h l k0 k r)) (k1 dq h l k0 k r)) = ad ratR (sc ratR (ratR.neg h) (ad ratR (Dv dq l (Cv A k0) t) (vs (Dv dq l (Cv A k0)) k))) (vl A r)
    rw [k1_s, k1_v A l k0 r k, sc_ad, ad_as]

/-- the steps from l in the plaquettes of a list -/
def k0 (l : Lk) : List P → List (Q × H4 Q × Lk)
  | [] => []
  | p :: R => k1 dq h l (ks p) (ks p) (k0 l R)

theorem k0_v (A : Lk → V3 Q) (l : Lk) : ∀ R, vl A (k0 dq ks h l R) = sc ratR (ratR.neg h) (Av dq ks R (Bv ks A) l)
  | [] => (sc_v0 _).symm
  | p :: R => by
    show vl A (k1 dq h l (ks p) (ks p) (k0 dq ks h l R)) = sc ratR (ratR.neg h) (ad ratR (vs (Dv dq l (Cv A (ks p))) (ks p)) (Av dq ks R (Bv ks A) l))
    rw [k1_v, k0_v A l R, sc_ad]

/-- **the steps of the smoothing** -/
def st (l : Lk) : List (Q × H4 Q × Lk) := (ratR.one, qo ratR, l) :: k0 dq ks h l R

/-- **one step** -/
theorem st_v (A : Lk → V3 Q) (l : Lk) : vl A (st dq ks R h l) = Sv dq ks R h A l := by
  show ad ratR (sc ratR ratR.one (rv (qo ratR) (A l))) (vl A (k0 dq ks h l R)) = ad ratR (A l) (sc ratR (ratR.neg h) (Av dq ks R (Bv ks A) l))
  rw [k0_v, rv_o, sc_1]

/-- **n steps** -/
theorem pw_v (A : Lk → V3 Q) : ∀ n l, vl A (pn (st dq ks R h) n l) = SmoothCov.pw dq ks R h A n l
  | 0, l => by
    show ad ratR (sc ratR ratR.one (rv (qo ratR) (A l))) v0 = A l
    rw [rv_o, sc_1]
    apply v3_ext <;>
    · dsimp only [ad, v0]
      lib_ring
  | n + 1, l => by
    show vl A (cp (pn (st dq ks R h) n) (st dq ks R h l)) = Sv dq ks R h (SmoothCov.pw dq ks R h A n) l
    rw [cp_v, vl_cg _ _ (pw_v A n), st_v]
end
end

end LoopDiag
#print axioms LoopDiag.ad_as
#print axioms LoopDiag.ad_0
#print axioms LoopDiag.sc_ad
#print axioms LoopDiag.sc_sc
#print axioms LoopDiag.sc_1
#print axioms LoopDiag.sc_v0
#print axioms LoopDiag.ap_v
#print axioms LoopDiag.cp_v
#print axioms LoopDiag.vl_cg
#print axioms LoopDiag.ap_u
#print axioms LoopDiag.cp_u
#print axioms LoopDiag.qn_o
#print axioms LoopDiag.pn_u
#print axioms LoopDiag.tr_v
#print axioms LoopDiag.t3_ad
#print axioms LoopDiag.t3_sc
#print axioms LoopDiag.t3_0
#print axioms LoopDiag.diag
#print axioms LoopDiag.ce_b
#print axioms LoopDiag.near
#print axioms LoopDiag.cs_v
#print axioms LoopDiag.k2_v
#print axioms LoopDiag.k1_v
#print axioms LoopDiag.k0_v
#print axioms LoopDiag.st_v
#print axioms LoopDiag.pw_v
#print axioms LoopDiag.ab_0
#print axioms LoopDiag.k1_s
