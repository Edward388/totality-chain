/-
  T153 ((infinity,1)-categories), part 23. found/IC23 — the prism
  Delta^2 x Delta^n, I: coordinates of its simplices, subcomplexes given by
  conditions on vertices (unions, indexed unions, restriction of partial
  maps), the subcomplex A0 = Lambda^2_1 x Delta^n ∪ Delta^2 x ∂Delta^n, and
  the staircase simplices
    sgm a b = <(0,0)..(0,a),(1,a)..(1,b),(2,b+1)..(2,n)>   (a <= b < n),
    tau a b = <(0,0)..(0,a),(1,a)..(1,b),(2,b)..(2,n)>     (a <= b <= n),
  their vertices, injectivity, and: a simplex all of whose vertices lie on a
  staircase is a pullback of it.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC22

namespace Found

namespace IC

open Simp

universe w

/-! ## subcomplexes: unions and restriction -/

def sOr {B : SSet.{w}} (S T : Sub B) : Sub B where
  P q z := S.P q z ∨ T.P q z
  P_eqv q {_ _} e h := h.elim (fun h => .inl (S.P_eqv q e h)) (fun h => .inr (T.P_eqv q e h))
  P_map g z h := h.elim (fun h => .inl (S.P_map g z h)) (fun h => .inr (T.P_map g z h))

def sEx {B : SSet.{w}} {ι : Type} (C : ι → Prop) (S : ι → Sub B) : Sub B where
  P q z := ∃ i, C i ∧ (S i).P q z
  P_eqv q {_ _} e h := match h with
    | ⟨i, c, h⟩ => ⟨i, c, (S i).P_eqv q e h⟩
  P_map g z h := match h with
    | ⟨i, c, h⟩ => ⟨i, c, (S i).P_map g z h⟩

/-- restriction of a partial map to a smaller subcomplex -/
def pres {B X : SSet.{w}} {A A' : Sub B} (F : PMap A X) (h : ∀ q z, A'.P q z → A.P q z) : PMap A' X where
  app q z hz := F.app q z (h q z hz)
  app_eqv q {_ _} e _ _ := F.app_eqv q e _ _
  nat g z hz := (X.obj _).trans (F.app_eqv _ ((B.obj _).refl _) _ _) (F.nat g z (h _ z hz))

/-! ## the prism -/

/-- the prism Delta^2 x Delta^n -/
abbrev Pr (n : Nat) : SSet.{w} := SProd (Simp.{w} 2) (Simp.{w} n)

section prism

variable {n : Nat}

def prU {q : Nat} (z : ((Pr.{w} n).obj (q : Nat)).car) : DHom q 2 := z.1.down
def prV {q : Nat} (z : ((Pr.{w} n).obj (q : Nat)).car) : DHom q n := z.2.down

theorem subst2 {Q : Nat → Nat → Prop} {x x' y y' : Nat} (hx : x = x') (hy : y = y') (h : Q x y) : Q x' y' := by
  cases hx; cases hy; exact h

/-- the subcomplex of simplices whose vertices satisfy Q -/
def SubV (Q : Nat → Nat → Prop) : Sub (Pr.{w} n) where
  P q z := ∀ r, r ≤ q → Q ((prU z).f r) ((prV z).f r)
  P_eqv _ {_ _} e h r hr := subst2 (e.1 r hr) (e.2 r hr) (h r hr)
  P_map g _ h r hr := h (g.f r) (g.bound r hr)

/-- A0 = Lambda^2_1 x Delta^n ∪ Delta^2 x ∂Delta^n -/
def A0 : Sub (Pr.{w} n) :=
  sOr (sOr (SubV (fun x _ => x ≠ 0)) (SubV (fun x _ => x ≠ 2)))
    (sEx (ι := Nat) (fun y => y ≤ n) (fun y => SubV (fun _ v => v ≠ y)))

end prism

/-! ## step functions -/

def stp (c i : Nat) : Nat := cond (gtb (c + 1) i) 0 1

theorem stp_lo {c i : Nat} (h : i ≤ c) : stp c i = 0 :=
  congrArg (fun t => cond t 0 1) (lt_gtb (c + 1) i (Nat.lt_succ_of_le h))
theorem stp_hi {c i : Nat} (h : c < i) : stp c i = 1 :=
  congrArg (fun t => cond t 0 1) (le_gtb (c + 1) i h)

theorem stp_le1 (c i : Nat) : stp c i ≤ 1 :=
  match Nat.lt_or_ge c i with
  | .inl h => by rw [stp_hi h]; exact Nat.le_refl 1
  | .inr h => by rw [stp_lo h]; exact Nat.zero_le 1

theorem stp_mono (c : Nat) {i j : Nat} (hij : i ≤ j) : stp c i ≤ stp c j :=
  match Nat.lt_or_ge c i with
  | .inl h => by rw [stp_hi h, stp_hi (Nat.lt_of_lt_of_le h hij)]; exact Nat.le_refl 1
  | .inr h => by rw [stp_lo h]; exact Nat.zero_le _

/-- the first coordinate of the staircases -/
def uW (a b i : Nat) : Nat := stp a i + stp (b + 1) i

def uD (a b d : Nat) : DHom d 2 :=
  ⟨uW a b, fun _ _ => Nat.add_le_add (stp_mono a (Nat.le_succ _)) (stp_mono (b + 1) (Nat.le_succ _)),
    fun i _ => Nat.add_le_add (stp_le1 a i) (stp_le1 (b + 1) i)⟩

section stairs

variable {a b : Nat} (hab : a ≤ b)

include hab in
theorem uW_0 {i : Nat} (h : i ≤ a) : uW a b i = 0 := by
  show stp a i + stp (b + 1) i = 0
  rw [stp_lo h, stp_lo (Nat.le_trans h (Nat.le_trans hab (Nat.le_succ b)))]

theorem uW_1 {y : Nat} (h1 : a ≤ y) (h2 : y ≤ b) : uW a b (y + 1) = 1 := by
  show stp a (y + 1) + stp (b + 1) (y + 1) = 1
  rw [stp_hi (Nat.lt_succ_of_le h1), stp_lo (Nat.succ_le_succ h2)]

include hab in
theorem uW_2 {i : Nat} (h : b + 1 < i) : uW a b i = 2 := by
  show stp a i + stp (b + 1) i = 2
  rw [stp_hi (Nat.lt_trans (Nat.lt_succ_of_le hab) h), stp_hi h]

theorem dg_0 {i : Nat} (h : i ≤ a) : dg a i = i := dg_lt (Nat.lt_succ_of_le h)
theorem dg_1 {y : Nat} (h : a ≤ y) : dg a (y + 1) = y := dg_ge (Nat.succ_le_succ h)

/-- second coordinate of tau -/
def vT (a b i : Nat) : Nat := dg a (dg (b + 1) i)

include hab in
theorem vT_0 {i : Nat} (h : i ≤ a) : vT a b i = i := by
  show dg a (dg (b + 1) i) = i
  rw [dg_lt (Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_trans hab (Nat.le_succ b)))), dg_0 h]

theorem vT_1 {y : Nat} (h1 : a ≤ y) (h2 : y ≤ b) : vT a b (y + 1) = y := by
  show dg a (dg (b + 1) (y + 1)) = y
  rw [dg_lt (Nat.lt_succ_of_le (Nat.succ_le_succ h2)), dg_1 h1]

include hab in
theorem vT_2 {y : Nat} (h : b ≤ y) : vT a b (y + 2) = y := by
  show dg a (dg (b + 1) (y + 1 + 1)) = y
  rw [dg_ge (Nat.succ_le_succ (Nat.succ_le_succ h))]
  exact dg_1 (Nat.le_trans hab h)

/-- vertices of sgm, by cases -/
theorem sg_cases {P : Nat → Prop} (h0 : ∀ i, i ≤ a → P i) (h1 : ∀ y, a ≤ y → y ≤ b → P (y + 1))
    (h2 : ∀ y, b + 1 ≤ y → P (y + 1)) : ∀ i, P i
  | 0 => h0 0 (Nat.zero_le a)
  | y + 1 => match Nat.lt_or_ge a (y + 1) with
    | .inr h => h0 _ h
    | .inl h => match Nat.lt_or_ge b y with
      | .inl h' => h2 y h'
      | .inr h' => h1 y (Nat.le_of_lt_succ h) h'

/-- vertices of tau, by cases -/
theorem ta_cases {P : Nat → Prop} (h0 : ∀ i, i ≤ a → P i) (h1 : ∀ y, a ≤ y → y ≤ b → P (y + 1))
    (h2 : ∀ y, b ≤ y → P (y + 2)) : ∀ i, P i
  | 0 => h0 0 (Nat.zero_le a)
  | 1 => match Nat.lt_or_ge a 1 with
    | .inr h => h0 _ h
    | .inl h => h1 0 (Nat.le_of_lt_succ h) (Nat.zero_le b)
  | y + 2 => match Nat.lt_or_ge a (y + 2) with
    | .inr h => h0 _ h
    | .inl h => match Nat.lt_or_ge y b with
      | .inl h'' => h1 (y + 1) (Nat.le_of_lt_succ h) (Nat.succ_le_of_lt h'')
      | .inr h'' => h2 y h''

end stairs

/-- vertices lying on sgm a b -/
def memS (a b x y : Nat) : Prop := (x = 0 ∧ y ≤ a) ∨ (x = 1 ∧ a ≤ y ∧ y ≤ b) ∨ (x = 2 ∧ b + 1 ≤ y)

/-- vertices lying on tau a b -/
def memT (a b x y : Nat) : Prop := (x = 0 ∧ y ≤ a) ∨ (x = 1 ∧ a ≤ y ∧ y ≤ b) ∨ (x = 2 ∧ b ≤ y)

/-- position of a vertex along the staircases -/
def idxS (x y : Nat) : Nat := y + stp 0 x
def idxT (x y : Nat) : Nat := y + x

section simplices

variable {n : Nat} {a b : Nat} (hab : a ≤ b)

/-- the staircase (n+1)-simplex sgm a b of the prism -/
def sgm (ha : a ≤ n) : ((Pr.{w} n).obj (n + 1 : Nat)).car :=
  (⟨uD a b (n + 1)⟩, ⟨degen n a ha⟩)

/-- the staircase (n+2)-simplex tau a b of the prism -/
def tau (ha : a ≤ n) (hb : b ≤ n) : ((Pr.{w} n).obj (n + 2 : Nat)).car :=
  (⟨uD a b (n + 2)⟩, ⟨dComp (degen (n + 1) (b + 1) (Nat.succ_le_succ hb)) (degen n a ha)⟩)

include hab in
theorem sgm_mem (i : Nat) : memS a b (uW a b i) (dg a i) :=
  sg_cases (P := fun i => memS a b (uW a b i) (dg a i))
    (fun i h => .inl ⟨uW_0 hab h, by rw [dg_0 h]; exact h⟩)
    (fun y h1 h2 => .inr (.inl ⟨uW_1 h1 h2, by rw [dg_1 h1]; exact ⟨h1, h2⟩⟩))
    (fun y h => .inr (.inr ⟨uW_2 hab (Nat.succ_lt_succ (Nat.lt_of_succ_le h)),
      by rw [dg_1 (Nat.le_trans hab (Nat.le_trans (Nat.le_succ b) h))]; exact h⟩)) i

include hab in
theorem tau_mem (i : Nat) : memT a b (uW a b i) (vT a b i) :=
  ta_cases (P := fun i => memT a b (uW a b i) (vT a b i))
    (fun i h => .inl ⟨uW_0 hab h, by rw [vT_0 hab h]; exact h⟩)
    (fun y h1 h2 => .inr (.inl ⟨uW_1 h1 h2, by rw [vT_1 h1 h2]; exact ⟨h1, h2⟩⟩))
    (fun y h => .inr (.inr ⟨uW_2 hab (Nat.succ_lt_succ (Nat.lt_succ_of_le h)), by rw [vT_2 hab h]; exact h⟩)) i

include hab in
theorem sgm_idx (i : Nat) : idxS (uW a b i) (dg a i) = i :=
  sg_cases (P := fun i => idxS (uW a b i) (dg a i) = i)
    (fun i h => by show dg a i + stp 0 (uW a b i) = i; rw [dg_0 h, uW_0 hab h, stp_lo (Nat.zero_le 0)]; exact rfl)
    (fun y h1 h2 => by
      show dg a (y + 1) + stp 0 (uW a b (y + 1)) = y + 1
      rw [dg_1 h1, uW_1 h1 h2, stp_hi (Nat.succ_pos 0)])
    (fun y h => by
      show dg a (y + 1) + stp 0 (uW a b (y + 1)) = y + 1
      rw [dg_1 (Nat.le_trans hab (Nat.le_trans (Nat.le_succ b) h)),
        uW_2 hab (Nat.succ_lt_succ (Nat.lt_of_succ_le h)), stp_hi (Nat.succ_pos 1)]) i

include hab in
theorem tau_idx (i : Nat) : idxT (uW a b i) (vT a b i) = i :=
  ta_cases (P := fun i => idxT (uW a b i) (vT a b i) = i)
    (fun i h => by show vT a b i + uW a b i = i; rw [vT_0 hab h, uW_0 hab h]; exact rfl)
    (fun y h1 h2 => by show vT a b (y + 1) + uW a b (y + 1) = y + 1; rw [vT_1 h1 h2, uW_1 h1 h2])
    (fun y h => by
      show vT a b (y + 2) + uW a b (y + 2) = y + 2
      rw [vT_2 hab h, uW_2 hab (Nat.succ_lt_succ (Nat.lt_succ_of_le h))]) i

include hab in
/-- a vertex on sgm is the vertex at its position -/
theorem sgm_at {x y : Nat} (h : memS a b x y) : uW a b (idxS x y) = x ∧ dg a (idxS x y) = y :=
  match h with
  | .inl ⟨hx, hy⟩ => by
    cases hx
    show uW a b (y + stp 0 0) = 0 ∧ dg a (y + stp 0 0) = y
    rw [stp_lo (Nat.le_refl 0)]
    exact ⟨uW_0 hab hy, dg_0 hy⟩
  | .inr (.inl ⟨hx, h1, h2⟩) => by
    cases hx
    show uW a b (y + stp 0 1) = 1 ∧ dg a (y + stp 0 1) = y
    rw [stp_hi (Nat.succ_pos 0)]
    exact ⟨uW_1 h1 h2, dg_1 h1⟩
  | .inr (.inr ⟨hx, hy2⟩) => by
    cases hx
    show uW a b (y + stp 0 2) = 2 ∧ dg a (y + stp 0 2) = y
    rw [stp_hi (Nat.succ_pos 1)]
    exact ⟨uW_2 hab (Nat.succ_lt_succ (Nat.lt_of_succ_le hy2)),
      dg_1 (Nat.le_trans hab (Nat.le_trans (Nat.le_succ b) hy2))⟩

include hab in
/-- a vertex on tau is the vertex at its position -/
theorem tau_at {x y : Nat} (h : memT a b x y) : uW a b (idxT x y) = x ∧ vT a b (idxT x y) = y :=
  match h with
  | .inl ⟨hx, hy⟩ => by
    cases hx
    exact ⟨uW_0 hab hy, vT_0 hab hy⟩
  | .inr (.inl ⟨hx, h1, h2⟩) => by
    cases hx
    exact ⟨uW_1 h1 h2, vT_1 h1 h2⟩
  | .inr (.inr ⟨hx, hy2⟩) => by
    cases hx
    exact ⟨uW_2 hab (Nat.succ_lt_succ (Nat.lt_succ_of_le hy2)), vT_2 hab hy2⟩

theorem idxS_mono {x x' y y' : Nat} (hx : x ≤ x') (hy : y ≤ y') : idxS x y ≤ idxS x' y' :=
  Nat.add_le_add hy (stp_mono 0 hx)

theorem idxT_mono {x x' y y' : Nat} (hx : x ≤ x') (hy : y ≤ y') : idxT x y ≤ idxT x' y' :=
  Nat.add_le_add hy hx

include hab in
/-- sgm is injective -/
theorem sgm_inj (ha : a ≤ n) (q : Nat) (g g' : DHom q (n + 1))
    (e : ((Pr.{w} n).obj (q : Nat)).eqv (mp (Pr.{w} n) g (sgm (b := b) ha)) (mp (Pr.{w} n) g' (sgm (b := b) ha))) :
    ∀ r, r ≤ q → g.f r = g'.f r := fun r hr =>
  (sgm_idx hab (g.f r)).symm.trans
    ((congrArg (fun x => idxS x (dg a (g.f r))) (e.1 r hr : uW a b (g.f r) = uW a b (g'.f r))).trans
      ((congrArg (fun y => idxS (uW a b (g'.f r)) y) (e.2 r hr : dg a (g.f r) = dg a (g'.f r))).trans (sgm_idx hab (g'.f r))))

include hab in
/-- tau is injective -/
theorem tau_inj (ha : a ≤ n) (hb : b ≤ n) (q : Nat) (g g' : DHom q (n + 2))
    (e : ((Pr.{w} n).obj (q : Nat)).eqv (mp (Pr.{w} n) g (tau ha hb)) (mp (Pr.{w} n) g' (tau ha hb))) :
    ∀ r, r ≤ q → g.f r = g'.f r := fun r hr =>
  (tau_idx hab (g.f r)).symm.trans
    ((congrArg (fun x => idxT x (vT a b (g.f r))) (e.1 r hr : uW a b (g.f r) = uW a b (g'.f r))).trans
      ((congrArg (fun y => idxT (uW a b (g'.f r)) y) (e.2 r hr : vT a b (g.f r) = vT a b (g'.f r))).trans (tau_idx hab (g'.f r))))

include hab in
/-- a simplex with all vertices on sgm is a pullback of sgm -/
theorem sgm_gen (ha : a ≤ n) {q : Nat} (z : ((Pr.{w} n).obj (q : Nat)).car)
    (h : (SubV (n := n) (memS a b)).P q z) :
    ∃ g : DHom q (n + 1), ((Pr.{w} n).obj (q : Nat)).eqv z (mp (Pr.{w} n) g (sgm (b := b) ha)) :=
  ⟨⟨fun r => idxS ((prU z).f r) ((prV z).f r),
    fun r hr => idxS_mono ((prU z).mono r hr) ((prV z).mono r hr),
    fun r hr => Nat.add_le_add ((prV z).bound r hr) (stp_le1 0 _)⟩,
   fun r hr => (sgm_at hab (h r hr)).1.symm, fun r hr => (sgm_at hab (h r hr)).2.symm⟩

include hab in
/-- a simplex with all vertices on tau is a pullback of tau -/
theorem tau_gen (ha : a ≤ n) (hb : b ≤ n) {q : Nat} (z : ((Pr.{w} n).obj (q : Nat)).car)
    (h : (SubV (n := n) (memT a b)).P q z) :
    ∃ g : DHom q (n + 2), ((Pr.{w} n).obj (q : Nat)).eqv z (mp (Pr.{w} n) g (tau ha hb)) :=
  ⟨⟨fun r => idxT ((prU z).f r) ((prV z).f r),
    fun r hr => idxT_mono ((prU z).mono r hr) ((prV z).mono r hr),
    fun r hr => Nat.add_le_add ((prV z).bound r hr) ((prU z).bound r hr)⟩,
   fun r hr => (tau_at hab (h r hr)).1.symm, fun r hr => (tau_at hab (h r hr)).2.symm⟩

end simplices

end IC

end Found

#print axioms Found.IC.pres
#print axioms Found.IC.A0
#print axioms Found.IC.sgm_mem
#print axioms Found.IC.tau_mem
#print axioms Found.IC.sgm_inj
#print axioms Found.IC.tau_inj
#print axioms Found.IC.sgm_gen
#print axioms Found.IC.tau_gen
#print axioms Found.IC.subst2
#print axioms Found.IC.stp_lo
#print axioms Found.IC.stp_hi
#print axioms Found.IC.stp_le1
#print axioms Found.IC.stp_mono
#print axioms Found.IC.uW_0
#print axioms Found.IC.uW_1
#print axioms Found.IC.uW_2
#print axioms Found.IC.dg_0
#print axioms Found.IC.dg_1
#print axioms Found.IC.vT_0
#print axioms Found.IC.vT_1
#print axioms Found.IC.vT_2
#print axioms Found.IC.sg_cases
#print axioms Found.IC.ta_cases
#print axioms Found.IC.sgm_idx
#print axioms Found.IC.tau_idx
#print axioms Found.IC.sgm_at
#print axioms Found.IC.tau_at
#print axioms Found.IC.idxS_mono
#print axioms Found.IC.idxT_mono
