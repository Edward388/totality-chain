/-
  ym/WordPol — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15a): products of links as polynomials in one link, and their derivatives.
  A word is a list of letters: a constant quaternion, a link j, or the inverse of a link j.  QP are quaternions of polynomials.
    ev_w     the word at a configuration is the value of a quaternion of polynomials WP in the coordinates of the link i
    cp_w     **the components of WP satisfy the hypothesis Cp of FieldId.cfg with the degree the number of letters**, so words may be used in the integration by parts
    dv_w     **the derivative along e at the link i is the sum over the places of the link: 2 e u for a link u, and its conjugate for the inverse, inserted at the place**
    dv_b     **its length is at most 2 k M**, k the number of places of the link i in the word and M the product of the bounds of the constants, for every configuration
  So the divergence of a field made of words counts the places of one link and not the size of the box.  The sum over the paths of the smoothing is not written here.
  DefClos.FamB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FieldId
import ym.SmoothDer
import ym.CubeBian

namespace WordPol

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum SliceGp LinkInv LinkPart LinkAt
open CubLink (DegLe)
open HomPos (pt4)
open CubeBian (pl tri4 qn_nn)
open RectStokes (qc_qm qn_qc)
open SU2Char (cN)

/-- quaternions of polynomials -/
structure QP where
  w : MP
  x : MP
  y : MP
  z : MP

def ng1 (P : MP) : MP := mpMul (mpC (ratR.neg ratR.one)) P
def s4 (a b c d : MP) : MP := mpAdd a (mpAdd b (mpAdd c d))

/-- the product -/
def mQ (a b : QP) : QP :=
  ⟨s4 (mpMul a.w b.w) (ng1 (mpMul a.x b.x)) (ng1 (mpMul a.y b.y)) (ng1 (mpMul a.z b.z)),
   s4 (mpMul a.w b.x) (mpMul a.x b.w) (mpMul a.y b.z) (ng1 (mpMul a.z b.y)),
   s4 (mpMul a.w b.y) (ng1 (mpMul a.x b.z)) (mpMul a.y b.w) (mpMul a.z b.x),
   s4 (mpMul a.w b.z) (mpMul a.x b.y) (ng1 (mpMul a.y b.x)) (mpMul a.z b.w)⟩
/-- a constant and the link -/
def cQ (q : H4 Q) : QP := ⟨mpC q.w, mpC q.v.x, mpC q.v.y, mpC q.v.z⟩
def vr (k : Nat) : MP := [(ratR.one, [k])]
def uQ : QP := ⟨vr 0, vr 1, vr 2, vr 3⟩
def uI : QP := ⟨vr 0, ng1 (vr 1), ng1 (vr 2), ng1 (vr 3)⟩

section
variable (ρ δ : Nat → Q)

/-- the value and the derivative -/
def eQ (P : QP) : H4 Q := ⟨evP ρ P.w, ⟨evP ρ P.x, evP ρ P.y, evP ρ P.z⟩⟩
def dQ (P : QP) : H4 Q := ⟨dP ρ δ P.w, ⟨dP ρ δ P.x, dP ρ δ P.y, dP ρ δ P.z⟩⟩

theorem ev_4 (a b c d : MP) : evP ρ (s4 a b c d) = ratR.add (evP ρ a) (ratR.add (evP ρ b) (ratR.add (evP ρ c) (evP ρ d))) := by
  unfold s4
  rw [evP_add, evP_add, evP_add]
  rfl
theorem ev_p (a b : MP) : evP ρ (mpMul a b) = ratR.mul (evP ρ a) (evP ρ b) := evP_mul ρ a b
theorem ev_n (a : MP) : evP ρ (ng1 a) = ratR.mul (ratR.neg ratR.one) (evP ρ a) := GramOp.ev_k ρ _ a
theorem dv_4 (a b c d : MP) : dP ρ δ (s4 a b c d) = ratR.add (dP ρ δ a) (ratR.add (dP ρ δ b) (ratR.add (dP ρ δ c) (dP ρ δ d))) := by
  show dP ρ δ (a ++ (b ++ (c ++ d))) = _
  rw [GradRest.dP_app, GradRest.dP_app, GradRest.dP_app]
theorem dv_n (a : MP) : dP ρ δ (ng1 a) = ratR.mul (ratR.neg ratR.one) (dP ρ δ a) := SmoothDer.dP_k ρ δ _ a

theorem ev_m (a b : QP) : eQ ρ (mQ a b) = qm ratR (eQ ρ a) (eQ ρ b) := by
  apply h4_ext <;>
  · dsimp only [eQ, mQ, qm, dot, cr, ad, sc]
    rw [ev_4]
    repeat rw [ev_n]
    repeat rw [ev_p]
    lib_ring

/-- the product rule -/
theorem dv_m (a b : QP) : dQ ρ δ (mQ a b) = pl (qm ratR (dQ ρ δ a) (eQ ρ b)) (qm ratR (eQ ρ a) (dQ ρ δ b)) := by
  apply h4_ext <;>
  · dsimp only [eQ, dQ, mQ, pl, qm, dot, cr, ad, sc]
    rw [dv_4]
    repeat rw [dv_n]
    repeat rw [GradRest.dP_mul]
    lib_ring

/-- the quaternion 0 -/
def q0 : H4 Q := ⟨ratR.zero, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩

theorem ev_c (q : H4 Q) : eQ ρ (cQ q) = q := by
  apply h4_ext <;> exact evP_C _ _
theorem dv_c (q : H4 Q) : dQ ρ δ (cQ q) = q0 := by
  have z : ∀ c : Q, dP ρ δ (mpC c) = ratR.zero := fun c => by
    show ratR.add (ratR.mul c ratR.zero) ratR.zero = ratR.zero
    lib_ring
  apply h4_ext <;> exact z _
theorem ev_v (k : Nat) : evP ρ (vr k) = ρ k := by
  show ratR.add (ratR.mul ratR.one (ratR.mul (ρ k) ratR.one)) ratR.zero = ρ k
  generalize ρ k = x
  lib_ring
theorem dv_v (k : Nat) : dP ρ δ (vr k) = δ k := by
  show ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul (ρ k) ratR.zero) (ratR.mul (δ k) ratR.one))) ratR.zero = δ k
  generalize ρ k = x
  generalize δ k = y
  lib_ring
end

theorem ev_u (u : H4 Q) : eQ (co u) uQ = u := by
  apply h4_ext <;> exact ev_v _ _
theorem ev_i (u : H4 Q) : eQ (co u) uI = qc ratR u := by
  apply h4_ext
  · exact ev_v _ _
  all_goals
    dsimp only [eQ, uI, qc, ng]
    rw [ev_n, ev_v]
    dsimp only [co, pt4]
    lib_ring

/-- 2 e u -/
def eu (e : V3 Q) (u : H4 Q) : H4 Q := pl (qm ratR ⟨ratR.zero, e⟩ u) (qm ratR ⟨ratR.zero, e⟩ u)

theorem du_u (e : V3 Q) (u : H4 Q) : dQ (co u) (dl e u) uQ = eu e u := by
  apply h4_ext <;> exact dv_v _ _ _
theorem du_i (e : V3 Q) (u : H4 Q) : dQ (co u) (dl e u) uI = qc ratR (eu e u) := by
  apply h4_ext
  · exact dv_v _ _ _
  · show dP (co u) (dl e u) (ng1 (vr 1)) = ratR.neg (dl e u 1)
    rw [dv_n, dv_v]
    generalize dl e u 1 = x
    lib_ring
  · show dP (co u) (dl e u) (ng1 (vr 2)) = ratR.neg (dl e u 2)
    rw [dv_n, dv_v]
    generalize dl e u 2 = x
    lib_ring
  · show dP (co u) (dl e u) (ng1 (vr 3)) = ratR.neg (dl e u 3)
    rw [dv_n, dv_v]
    generalize dl e u 3 = x
    lib_ring

/-! ## words -/

/-- letters: a constant with a bound, a link, the inverse of a link -/
inductive Lt where
  | c (q : H4 Q) (m : Q)
  | l (j : Nat)
  | r (j : Nat)

section
variable (n : Nat)

/-- the value of a letter and of a word -/
def lv (x : Cf ratR n) : Lt → H4 Q
  | Lt.c q _ => q
  | Lt.l j => vl ratR n x j
  | Lt.r j => qc ratR (vl ratR n x j)
def wv (x : Cf ratR n) : List Lt → H4 Q
  | [] => qo ratR
  | a :: k => qm ratR (lv n x a) (wv x k)

/-- a choice -/
def ch {T : Type} {i j : Nat} (d : Decidable (i = j)) (a b : T) : T := match d with
  | isTrue _ => a
  | isFalse _ => b

variable (i : Nat)

/-- the polynomials -/
def lp (x : Cf ratR n) : Lt → QP
  | Lt.c q _ => cQ q
  | Lt.l j => ch (Nat.decEq i j) uQ (cQ (vl ratR n x j))
  | Lt.r j => ch (Nat.decEq i j) uI (cQ (qc ratR (vl ratR n x j)))
def WP (x : Cf ratR n) : List Lt → QP
  | [] => cQ (qo ratR)
  | a :: k => mQ (lp n i x a) (WP x k)

/-- the derivative of a letter -/
def ld (e : V3 Q) (x : Cf ratR n) : Lt → H4 Q
  | Lt.c _ _ => q0
  | Lt.l j => ch (Nat.decEq i j) (eu e (vl ratR n x i)) q0
  | Lt.r j => ch (Nat.decEq i j) (qc ratR (eu e (vl ratR n x i))) q0
/-- the derivative of a word: the sum over the places -/
def wd (e : V3 Q) (x : Cf ratR n) : List Lt → H4 Q
  | [] => q0
  | a :: k => pl (qm ratR (ld n i e x a) (wv n x k)) (qm ratR (lv n x a) (wd e x k))

theorem ev_l (x : Cf ratR n) : ∀ a, eQ (co (vl ratR n x i)) (lp n i x a) = lv n x a
  | Lt.c q _ => ev_c _ q
  | Lt.l j => by
    show eQ _ (ch (Nat.decEq i j) uQ (cQ (vl ratR n x j))) = vl ratR n x j
    unfold ch
    cases Nat.decEq i j with
    | isTrue h => exact (ev_u _).trans (congrArg (vl ratR n x) h)
    | isFalse _ => exact ev_c _ _
  | Lt.r j => by
    show eQ _ (ch (Nat.decEq i j) uI (cQ (qc ratR (vl ratR n x j)))) = qc ratR (vl ratR n x j)
    unfold ch
    cases Nat.decEq i j with
    | isTrue h => exact (ev_i _).trans (congrArg (fun j => qc ratR (vl ratR n x j)) h)
    | isFalse _ => exact ev_c _ _

/-- **the value** -/
theorem ev_w (x : Cf ratR n) : ∀ k, eQ (co (vl ratR n x i)) (WP n i x k) = wv n x k
  | [] => ev_c _ _
  | a :: k => by
    show eQ _ (mQ (lp n i x a) (WP n i x k)) = qm ratR (lv n x a) (wv n x k)
    rw [ev_m, ev_l, ev_w x k]

theorem dv_l (e : V3 Q) (x : Cf ratR n) : ∀ a, dQ (co (vl ratR n x i)) (dl e (vl ratR n x i)) (lp n i x a) = ld n i e x a
  | Lt.c q _ => dv_c _ _ q
  | Lt.l j => by
    show dQ _ _ (ch (Nat.decEq i j) uQ (cQ (vl ratR n x j))) = ch (Nat.decEq i j) _ _
    unfold ch
    cases Nat.decEq i j with
    | isTrue _ => exact du_u _ _
    | isFalse _ => exact dv_c _ _ _
  | Lt.r j => by
    show dQ _ _ (ch (Nat.decEq i j) uI (cQ (qc ratR (vl ratR n x j)))) = ch (Nat.decEq i j) _ _
    unfold ch
    cases Nat.decEq i j with
    | isTrue _ => exact du_i _ _
    | isFalse _ => exact dv_c _ _ _

/-- **the derivative** -/
theorem dv_w (e : V3 Q) (x : Cf ratR n) : ∀ k, dQ (co (vl ratR n x i)) (dl e (vl ratR n x i)) (WP n i x k) = wd n i e x k
  | [] => dv_c _ _ _
  | a :: k => by
    show dQ _ _ (mQ (lp n i x a) (WP n i x k)) = pl (qm ratR (ld n i e x a) (wv n x k)) (qm ratR (lv n x a) (wd n i e x k))
    rw [dv_m, dv_l, dv_w e x k, ev_l, ev_w]

/-! ## degree and variables -/

/-- the four components satisfy a condition -/
structure Al (p : MP → Prop) (P : QP) : Prop where
  w : p P.w
  x : p P.x
  y : p P.y
  z : p P.z

theorem vm (a b : QP) (h : Al (MPIdent.VarsLt 4) a) (h' : Al (MPIdent.VarsLt 4) b) : Al (MPIdent.VarsLt 4) (mQ a b) := by
  have m : ∀ {p q : MP}, MPIdent.VarsLt 4 p → MPIdent.VarsLt 4 q → MPIdent.VarsLt 4 (mpMul p q) := fun a b => MPIdent.vl_mul b a
  have g : ∀ {p q : MP}, MPIdent.VarsLt 4 p → MPIdent.VarsLt 4 q → MPIdent.VarsLt 4 (ng1 (mpMul p q)) := fun a b => MPIdent.vl_mul (MPIdent.vl_mul b a) (MPIdent.vl_C 4 _)
  have s : ∀ {a b c d : MP}, MPIdent.VarsLt 4 a → MPIdent.VarsLt 4 b → MPIdent.VarsLt 4 c → MPIdent.VarsLt 4 d → MPIdent.VarsLt 4 (s4 a b c d) := fun a b c d =>
    MPIdent.vl_app a (MPIdent.vl_app b (MPIdent.vl_app c d))
  exact ⟨s (m h.w h'.w) (g h.x h'.x) (g h.y h'.y) (g h.z h'.z), s (m h.w h'.x) (m h.x h'.w) (m h.y h'.z) (g h.z h'.y),
    s (m h.w h'.y) (g h.x h'.z) (m h.y h'.w) (m h.z h'.x), s (m h.w h'.z) (m h.x h'.y) (g h.y h'.x) (m h.z h'.w)⟩

theorem dg_n (D : Nat) (P : MP) (h : DegLe D P) : DegLe D (ng1 P) := by
  have a := dg_mul 0 D P h _ (PolyMap.dg_c 0 (ratR.neg ratR.one))
  rw [Nat.zero_add] at a
  exact a

theorem dm (D E : Nat) (a b : QP) (h : Al (DegLe D) a) (h' : Al (DegLe E) b) : Al (DegLe (D + E)) (mQ a b) := by
  have m : ∀ {p q : MP}, DegLe D p → DegLe E q → DegLe (D + E) (mpMul p q) := fun a b => dg_mul D E _ b _ a
  have g : ∀ {p q : MP}, DegLe D p → DegLe E q → DegLe (D + E) (ng1 (mpMul p q)) := fun a b => dg_n _ _ (dg_mul D E _ b _ a)
  have s : ∀ {a b c d : MP}, DegLe (D + E) a → DegLe (D + E) b → DegLe (D + E) c → DegLe (D + E) d → DegLe (D + E) (s4 a b c d) := fun a b c d =>
    dg_app _ _ _ a (dg_app _ _ _ b (dg_app _ _ _ c d))
  exact ⟨s (m h.w h'.w) (g h.x h'.x) (g h.y h'.y) (g h.z h'.z), s (m h.w h'.x) (m h.x h'.w) (m h.y h'.z) (g h.z h'.y),
    s (m h.w h'.y) (g h.x h'.z) (m h.y h'.w) (m h.z h'.x), s (m h.w h'.z) (m h.x h'.y) (g h.y h'.x) (m h.z h'.w)⟩

theorem vr_v (k : Nat) (h : k < 4) : MPIdent.VarsLt 4 (vr k) := fun t ht v hv => by
  cases ht with
  | head =>
    cases hv with
    | head => exact h
    | tail _ m => exact nomatch m
  | tail _ m => exact nomatch m
theorem vr_d (k : Nat) : DegLe 1 (vr k) := fun t ht => by
  cases ht with
  | head => exact Nat.le_refl 1
  | tail _ m => exact nomatch m

theorem c_v (q : H4 Q) : Al (MPIdent.VarsLt 4) (cQ q) := ⟨MPIdent.vl_C 4 _, MPIdent.vl_C 4 _, MPIdent.vl_C 4 _, MPIdent.vl_C 4 _⟩
theorem c_d (D : Nat) (q : H4 Q) : Al (DegLe D) (cQ q) := ⟨PolyMap.dg_c D _, PolyMap.dg_c D _, PolyMap.dg_c D _, PolyMap.dg_c D _⟩
theorem u_v : Al (MPIdent.VarsLt 4) uQ := ⟨vr_v 0 (by decide), vr_v 1 (by decide), vr_v 2 (by decide), vr_v 3 (by decide)⟩
theorem u_d : Al (DegLe 1) uQ := ⟨vr_d 0, vr_d 1, vr_d 2, vr_d 3⟩
theorem i_v : Al (MPIdent.VarsLt 4) uI :=
  ⟨vr_v 0 (by decide), MPIdent.vl_mul (vr_v 1 (by decide)) (MPIdent.vl_C 4 _), MPIdent.vl_mul (vr_v 2 (by decide)) (MPIdent.vl_C 4 _), MPIdent.vl_mul (vr_v 3 (by decide)) (MPIdent.vl_C 4 _)⟩
theorem i_d : Al (DegLe 1) uI := ⟨vr_d 0, dg_n 1 _ (vr_d 1), dg_n 1 _ (vr_d 2), dg_n 1 _ (vr_d 3)⟩

theorem ch_p {T : Type} {i j : Nat} (d : Decidable (i = j)) (a b : T) (p : T → Prop) (h : p a) (h' : p b) : p (ch d a b) := by
  unfold ch
  cases d with
  | isTrue _ => exact h
  | isFalse _ => exact h'

theorem l_v (x : Cf ratR n) : ∀ a, Al (MPIdent.VarsLt 4) (lp n i x a)
  | Lt.c q _ => c_v q
  | Lt.l _ => ch_p _ _ _ _ u_v (c_v _)
  | Lt.r _ => ch_p _ _ _ _ i_v (c_v _)
theorem l_d (x : Cf ratR n) : ∀ a, Al (DegLe 1) (lp n i x a)
  | Lt.c q _ => c_d 1 q
  | Lt.l _ => ch_p _ _ _ _ u_d (c_d 1 _)
  | Lt.r _ => ch_p _ _ _ _ i_d (c_d 1 _)

theorem w_v (x : Cf ratR n) : ∀ k, Al (MPIdent.VarsLt 4) (WP n i x k)
  | [] => c_v _
  | a :: k => vm _ _ (l_v n i x a) (w_v x k)
theorem w_d (x : Cf ratR n) : ∀ k : List Lt, Al (DegLe k.length) (WP n i x k)
  | [] => c_d 0 _
  | a :: k => by
    have h := dm 1 k.length _ _ (l_d n i x a) (w_d x k)
    rw [Nat.add_comm] at h
    exact h

/-- the polynomials do not depend on the link i -/
theorem l_st (u : Un ratR) (x : Cf ratR n) : ∀ a, lp n i (LinkAt.st u n i x) a = lp n i x a
  | Lt.c _ _ => rfl
  | Lt.l j => by
    show ch (Nat.decEq i j) uQ (cQ (vl ratR n (LinkAt.st u n i x) j)) = ch (Nat.decEq i j) uQ (cQ (vl ratR n x j))
    unfold ch
    cases Nat.decEq i j with
    | isTrue _ => rfl
    | isFalse h => exact congrArg cQ (vl_j u n i j x h)
  | Lt.r j => by
    show ch (Nat.decEq i j) uI (cQ (qc ratR (vl ratR n (LinkAt.st u n i x) j))) = ch (Nat.decEq i j) uI (cQ (qc ratR (vl ratR n x j)))
    unfold ch
    cases Nat.decEq i j with
    | isTrue _ => rfl
    | isFalse h => exact congrArg (fun q => cQ (qc ratR q)) (vl_j u n i j x h)
theorem w_st (u : Un ratR) (x : Cf ratR n) : ∀ k, WP n i (LinkAt.st u n i x) k = WP n i x k
  | [] => rfl
  | a :: k => by
    show mQ (lp n i (LinkAt.st u n i x) a) (WP n i (LinkAt.st u n i x) k) = mQ (lp n i x a) (WP n i x k)
    rw [l_st, w_st u x k]

/-- **the components in the integration by parts** -/
theorem cp_w (k : List Lt) : FieldId.Cp n i k.length (fun x => (WP n i x k).x) ∧ FieldId.Cp n i k.length (fun x => (WP n i x k).y) ∧
    FieldId.Cp n i k.length (fun x => (WP n i x k).z) ∧ FieldId.Cp n i k.length (fun x => (WP n i x k).w) :=
  ⟨⟨fun x => (w_v n i x k).x, fun x => (w_d n i x k).x, fun u x => congrArg QP.x (w_st n i u x k)⟩,
   ⟨fun x => (w_v n i x k).y, fun x => (w_d n i x k).y, fun u x => congrArg QP.y (w_st n i u x k)⟩,
   ⟨fun x => (w_v n i x k).z, fun x => (w_d n i x k).z, fun u x => congrArg QP.z (w_st n i u x k)⟩,
   ⟨fun x => (w_v n i x k).w, fun x => (w_d n i x k).w, fun u x => congrArg QP.w (w_st n i u x k)⟩⟩

/-! ## the length -/

/-- the bound of a letter, of a word, and the number of the places of the link i -/
def lb : Lt → Q
  | Lt.c _ m => m
  | Lt.l _ => ratR.one
  | Lt.r _ => ratR.one
def wb : List Lt → Q
  | [] => ratR.one
  | a :: k => ratR.mul (lb a) (wb k)
/-- the places of the link i -/
def pp : Lt → Nat
  | Lt.c _ _ => 0
  | Lt.l j => ch (Nat.decEq i j) 1 0
  | Lt.r j => ch (Nat.decEq i j) 1 0
def pc : List Lt → Nat
  | [] => 0
  | a :: k => pp i a + pc k
/-- the constants are within their bounds -/
def Oa : Lt → Prop
  | Lt.c q m => ratO.le ratR.zero m ∧ ratO.le (qn ratR q) (ratR.mul m m)
  | Lt.l _ => True
  | Lt.r _ => True
def Ob : List Lt → Prop
  | [] => True
  | a :: k => Oa a ∧ Ob k

theorem cn_a (m : Nat) : ∀ n, cN ratR (n + m) = ratR.add (cN ratR n) (cN ratR m)
  | 0 => by
    rw [Nat.zero_add]
    exact (ratR.zero_add _).symm
  | n + 1 => by
    rw [Nat.succ_add]
    show ratR.add ratR.one (cN ratR (n + m)) = ratR.add (ratR.add ratR.one (cN ratR n)) (cN ratR m)
    rw [cn_a m n]
    lib_ring

theorem pr_b (a b : H4 Q) (s t : Q) (ha : ratO.le (qn ratR a) (ratR.mul s s)) (hb : ratO.le (qn ratR b) (ratR.mul t t)) :
    ratO.le (qn ratR (qm ratR a b)) (ratR.mul (ratR.mul s t) (ratR.mul s t)) := by
  rw [SheetSum.qn_mul]
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ ha) (qn_nn b)) (ratO.mul_nonneg _ _ (SphPos.sq0 s) (UVRec.to_sub ratR ratO _ _ hb))) ?_
  generalize qn ratR a = x
  generalize qn ratR b = y
  lib_ring

/-- the number 2 -/
def two : Q := ratR.add ratR.one ratR.one

theorem eu_b (e : V3 Q) (he : nr ratR e = ratR.one) (u : H4 Q) (hu : qn ratR u = ratR.one) : qn ratR (eu e u) = ratR.mul two two := by
  have a : ∀ q : H4 Q, qn ratR (pl q q) = ratR.mul (ratR.mul two two) (qn ratR q) := fun q => by
    dsimp only [pl, qn, nr, dot, ad, two]
    lib_ring
  have b : qn ratR ⟨ratR.zero, e⟩ = nr ratR e := by
    show ratR.add (ratR.mul ratR.zero ratR.zero) (nr ratR e) = nr ratR e
    generalize nr ratR e = x
    lib_ring
  unfold eu
  rw [a, SheetSum.qn_mul, b, he, hu]
  lib_ring

theorem q0_n : qn ratR q0 = ratR.zero := by
  dsimp only [qn, q0, nr, dot]
  lib_ring

theorem lb_0 : ∀ a, Oa a → ratO.le ratR.zero (lb a)
  | Lt.c _ _, h => h.1
  | Lt.l _, _ => LimLe.one_pos.1
  | Lt.r _, _ => LimLe.one_pos.1
theorem wb_0 : ∀ k, Ob k → ratO.le ratR.zero (wb k)
  | [], _ => LimLe.one_pos.1
  | a :: k, h => ratO.mul_nonneg _ _ (lb_0 a h.1) (wb_0 k h.2)

theorem lv_b (x : Cf ratR n) : ∀ a, Oa a → ratO.le (qn ratR (lv n x a)) (ratR.mul (lb a) (lb a))
  | Lt.c _ _, h => h.2
  | Lt.l j, _ => R2aAbs.leq ratR ratO _ _ ((vl_un ratR n x j).trans (ratR.one_mul _).symm)
  | Lt.r j, _ => R2aAbs.leq ratR ratO _ _ (((qn_qc ratR _).trans (vl_un ratR n x j)).trans (ratR.one_mul _).symm)

theorem wv_b (x : Cf ratR n) : ∀ k, Ob k → ratO.le (qn ratR (wv n x k)) (ratR.mul (wb k) (wb k))
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
      show qn ratR (qo ratR) = ratR.mul ratR.one ratR.one
      dsimp only [qn, qo, nr, dot]
      lib_ring)
  | a :: k, h => pr_b _ _ _ _ (lv_b n x a h.1) (wv_b x k h.2)

/-- the bound of the derivative of a letter -/
def tb (a : Lt) : Q := ratR.mul (ratR.mul two (cN ratR (pp i a))) (lb a)

theorem ch_b (j : Nat) (q : H4 Q) (h : qn ratR q = ratR.mul two two) :
    ratO.le (qn ratR (ch (Nat.decEq i j) q q0)) (ratR.mul (ratR.mul (ratR.mul two (cN ratR (ch (Nat.decEq i j) 1 0))) ratR.one) (ratR.mul (ratR.mul two (cN ratR (ch (Nat.decEq i j) 1 0))) ratR.one)) := by
  unfold ch
  cases Nat.decEq i j with
  | isTrue _ =>
    refine R2aAbs.leq ratR ratO _ _ (h.trans ?_)
    show _ = ratR.mul (ratR.mul (ratR.mul two (ratR.add ratR.one ratR.zero)) ratR.one) (ratR.mul (ratR.mul two (ratR.add ratR.one ratR.zero)) ratR.one)
    generalize two = t
    lib_ring
  | isFalse _ =>
    refine R2aAbs.leq ratR ratO _ _ (q0_n.trans ?_)
    show _ = ratR.mul (ratR.mul (ratR.mul two ratR.zero) ratR.one) (ratR.mul (ratR.mul two ratR.zero) ratR.one)
    generalize two = t
    lib_ring

theorem ld_b (e : V3 Q) (he : nr ratR e = ratR.one) (x : Cf ratR n) : ∀ a, ratO.le (qn ratR (ld n i e x a)) (ratR.mul (tb i a) (tb i a))
  | Lt.c q m => by
    refine R2aAbs.leq ratR ratO _ _ (q0_n.trans ?_)
    show _ = ratR.mul (ratR.mul (ratR.mul two ratR.zero) m) (ratR.mul (ratR.mul two ratR.zero) m)
    generalize two = t
    lib_ring
  | Lt.l j => ch_b i j _ (eu_b e he _ (vl_un ratR n x i))
  | Lt.r j => ch_b i j _ ((qn_qc ratR _).trans (eu_b e he _ (vl_un ratR n x i)))

theorem two_0 : ratO.le ratR.zero two := nn_add ratR ratO _ _ LimLe.one_pos.1 LimLe.one_pos.1
theorem cn_0 (k : Nat) : ratO.le ratR.zero (cN ratR k) := B2Box.cN_nn ratR ratO LimLe.one_pos.1 k

/-- **the length of the derivative** -/
theorem dv_b (e : V3 Q) (he : nr ratR e = ratR.one) (x : Cf ratR n) : ∀ k, Ob k →
    ratO.le (qn ratR (wd n i e x k)) (ratR.mul (ratR.mul (ratR.mul two (cN ratR (pc i k))) (wb k)) (ratR.mul (ratR.mul two (cN ratR (pc i k))) (wb k)))
  | [], _ => by
    refine R2aAbs.leq ratR ratO _ _ (q0_n.trans ?_)
    show _ = ratR.mul (ratR.mul (ratR.mul two ratR.zero) ratR.one) (ratR.mul (ratR.mul two ratR.zero) ratR.one)
    generalize two = t
    lib_ring
  | a :: k, h => by
    have w0 := wb_0 k h.2
    have l0 := lb_0 a h.1
    have t := tri4 _ _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ two_0 (cn_0 (pp i a))) l0) w0)
      (ratO.mul_nonneg _ _ l0 (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ two_0 (cn_0 (pc i k))) w0))
      (pr_b _ _ _ _ (ld_b n i e he x a) (wv_b n x k h.2)) (pr_b _ _ _ _ (lv_b n x a h.1) (dv_b e he x k h.2))
    refine ratO.le_trans _ _ _ t (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.mul (ratR.mul (ratR.mul two (cN ratR (pp i a + pc i k))) (ratR.mul (lb a) (wb k))) (ratR.mul (ratR.mul two (cN ratR (pp i a + pc i k))) (ratR.mul (lb a) (wb k)))
    rw [cn_a]
    generalize two = t
    generalize cN ratR (pp i a) = c
    generalize cN ratR (pc i k) = d
    generalize lb a = l
    generalize wb k = w
    lib_ring
end

end WordPol
#print axioms WordPol.ev_4
#print axioms WordPol.ev_n
#print axioms WordPol.dv_4
#print axioms WordPol.dv_n
#print axioms WordPol.ev_m
#print axioms WordPol.dv_m
#print axioms WordPol.ev_c
#print axioms WordPol.dv_c
#print axioms WordPol.ev_v
#print axioms WordPol.dv_v
#print axioms WordPol.ev_u
#print axioms WordPol.ev_i
#print axioms WordPol.du_u
#print axioms WordPol.du_i
#print axioms WordPol.ev_l
#print axioms WordPol.ev_w
#print axioms WordPol.dv_l
#print axioms WordPol.dv_w
#print axioms WordPol.vm
#print axioms WordPol.dg_n
#print axioms WordPol.dm
#print axioms WordPol.vr_v
#print axioms WordPol.vr_d
#print axioms WordPol.c_v
#print axioms WordPol.c_d
#print axioms WordPol.u_v
#print axioms WordPol.u_d
#print axioms WordPol.i_v
#print axioms WordPol.i_d
#print axioms WordPol.ch_p
#print axioms WordPol.l_v
#print axioms WordPol.l_d
#print axioms WordPol.w_v
#print axioms WordPol.w_d
#print axioms WordPol.l_st
#print axioms WordPol.w_st
#print axioms WordPol.cp_w
#print axioms WordPol.cn_a
#print axioms WordPol.pr_b
#print axioms WordPol.eu_b
#print axioms WordPol.q0_n
#print axioms WordPol.lb_0
#print axioms WordPol.wb_0
#print axioms WordPol.lv_b
#print axioms WordPol.wv_b
#print axioms WordPol.ch_b
#print axioms WordPol.ld_b
#print axioms WordPol.two_0
#print axioms WordPol.cn_0
#print axioms WordPol.dv_b
#print axioms WordPol.ev_p
