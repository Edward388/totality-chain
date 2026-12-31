/-
  T153 ((infinity,1)-categories), part 26. found/IC26 — the prism
  Delta^2 x Delta^n, IV (Joyal; Rezk 78.5): every simplex of the prism lies
  on a staircase tau a b, so running the filtration of IC24–IC25 to the end
  gives: if X is a quasi-category, every map
    Lambda^2_1 x Delta^n ∪ Delta^2 x ∂Delta^n -> X
  extends to Delta^2 x Delta^n -> X  (prism_ext).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC25

namespace Found

namespace IC

open Simp

universe w

/-! ## running maxima -/

def sel (c : Nat) (U V : Nat → Nat) (r : Nat) : Nat := cond (gtb (c + 1) (U r)) (V r) 0

theorem sel_lo {c : Nat} {U V : Nat → Nat} {r : Nat} (h : U r ≤ c) : sel c U V r = V r :=
  congrArg (fun t => cond t (V r) 0) (lt_gtb (c + 1) (U r) (Nat.lt_succ_of_le h))

theorem sel_le {c : Nat} {U V : Nat → Nat} {r t : Nat} (h : U r ≤ c → V r ≤ t) : sel c U V r ≤ t :=
  match Nat.lt_or_ge c (U r) with
  | .inl h' => by
    have e : sel c U V r = 0 := congrArg (fun t => cond t (V r) 0) (le_gtb (c + 1) (U r) h')
    rw [e]; exact Nat.zero_le t
  | .inr h' => by rw [sel_lo h']; exact h h'

def mx2 (x y : Nat) : Nat := cond (gtb x y) x y

theorem mx2_gt {x y : Nat} (h : y < x) : mx2 x y = x := congrArg (fun t => cond t x y) (lt_gtb x y h)
theorem mx2_ge {x y : Nat} (h : x ≤ y) : mx2 x y = y := congrArg (fun t => cond t x y) (le_gtb x y h)

theorem le_mx2_l (x y : Nat) : x ≤ mx2 x y :=
  match Nat.lt_or_ge y x with
  | .inl h => by rw [mx2_gt h]; exact Nat.le_refl x
  | .inr h => by rw [mx2_ge h]; exact h

theorem le_mx2_r (x y : Nat) : y ≤ mx2 x y :=
  match Nat.lt_or_ge y x with
  | .inl h => by rw [mx2_gt h]; exact Nat.le_of_lt h
  | .inr h => by rw [mx2_ge h]; exact Nat.le_refl y

theorem mx2_le {x y t : Nat} (hx : x ≤ t) (hy : y ≤ t) : mx2 x y ≤ t :=
  match Nat.lt_or_ge y x with
  | .inl h => by rw [mx2_gt h]; exact hx
  | .inr h => by rw [mx2_ge h]; exact hy

/-- max of V r over r <= q with U r <= c (0 if none) -/
def mxv (c : Nat) (U V : Nat → Nat) : Nat → Nat
  | 0 => sel c U V 0
  | q + 1 => mx2 (mxv c U V q) (sel c U V (q + 1))

theorem le_mxv {c : Nat} {U V : Nat → Nat} : ∀ q r, r ≤ q → U r ≤ c → V r ≤ mxv c U V q
  | 0, r, hr, hu => by
    have e := Nat.eq_zero_of_le_zero hr
    subst e
    show V 0 ≤ sel c U V 0
    rw [sel_lo hu]
    exact Nat.le_refl _
  | q + 1, r, hr, hu => match Nat.lt_or_ge r (q + 1) with
    | .inl h => Nat.le_trans (le_mxv q r (Nat.le_of_lt_succ h) hu) (le_mx2_l _ _)
    | .inr h => by
      have e := Nat.le_antisymm hr h
      subst e
      have h1 : V (q + 1) ≤ sel c U V (q + 1) := by rw [sel_lo hu]; exact Nat.le_refl _
      exact Nat.le_trans h1 (le_mx2_r _ _)

theorem mxv_le {c : Nat} {U V : Nat → Nat} {t : Nat} : ∀ q, (∀ r, r ≤ q → U r ≤ c → V r ≤ t) → mxv c U V q ≤ t
  | 0, h => sel_le (h 0 (Nat.le_refl 0))
  | q + 1, h => mx2_le (mxv_le q (fun r hr => h r (Nat.le_succ_of_le hr))) (sel_le (h (q + 1) (Nat.le_refl _)))

/-! ## every simplex of the prism lies on a staircase -/

theorem before {n q : Nat} {U : DHom q 2} {V : DHom q n} {r r' : Nat} (hr : r ≤ q) (hr' : r' ≤ q)
    (h : U.f r' < U.f r) : V.f r' ≤ V.f r :=
  match Nat.lt_or_ge r' r with
  | .inl h' => dmono V (Nat.le_of_lt h') hr
  | .inr h' => absurd (dmono U h' hr') (Nat.not_le_of_gt h)

theorem cover {n q : Nat} (z : ((Pr.{w} n).obj (q : Nat)).car) : (PreT.{w} n 0 (n + 1)).P q z :=
  have hab : mxv 0 (prU z).f (prV z).f q ≤ mxv 1 (prU z).f (prV z).f q :=
    mxv_le q (fun r hr hu => le_mxv q r hr (Nat.le_trans hu (Nat.zero_le 1)))
  have hb : mxv 1 (prU z).f (prV z).f q ≤ n := mxv_le q (fun r hr _ => (prV z).bound r hr)
  .inr (.inr ⟨(mxv 0 (prU z).f (prV z).f q, mxv 1 (prU z).f (prV z).f q),
    ⟨hab, hb, .inl (Nat.lt_succ_of_le hb)⟩, fun r hr =>
    match Nat.lt_or_ge 0 ((prU z).f r) with
    | .inr h0 => .inl ⟨Nat.eq_zero_of_le_zero h0, le_mxv q r hr h0⟩
    | .inl h0 => match Nat.lt_or_ge 1 ((prU z).f r) with
      | .inr h1 => .inr (.inl ⟨Nat.le_antisymm h1 h0,
          mxv_le q (fun _ hr' hu' => before hr hr' (Nat.lt_of_le_of_lt hu' h0)), le_mxv q r hr h1⟩)
      | .inl h1 => .inr (.inr ⟨Nat.le_antisymm ((prU z).bound r hr) h1,
          mxv_le q (fun _ hr' hu' => before hr hr' (Nat.lt_of_le_of_lt hu' h1))⟩)⟩)

/-! ## running the filtration -/

section run

variable {B X : SSet.{w}} {Z0 : Sub B} {F0 : PMap Z0 X}

theorem ext_mono {S S' : Sub B} (h : ∀ q z, S'.P q z → S.P q z) (hE : Ext Z0 F0 S) : Ext Z0 F0 S' :=
  match hE with
  | ⟨G, hG⟩ => ⟨pres G h, fun q z h0 hS' => hG q z h0 (h q z hS')⟩

theorem ext_base {S : Sub B} (h : ∀ q z, S.P q z → Z0.P q z) : Ext Z0 F0 S :=
  ⟨pres F0 h, fun q z _ _ => F0.app_eqv q ((B.obj _).refl z) _ _⟩

end run

theorem preS_base {n q : Nat} (z : ((Pr.{w} n).obj (q : Nat)).car) (h : (PreS.{w} n 0 0).P q z) : (A0.{w} (n := n)).P q z :=
  match h with
  | .inl h0 => h0
  | .inr ⟨_, ⟨_, _, e⟩, _⟩ => e.elim (fun h => absurd h (Nat.not_lt_zero _)) (fun ⟨_, h⟩ => absurd h (Nat.not_lt_zero _))

theorem preT_base {n q : Nat} (z : ((Pr.{w} n).obj (q : Nat)).car) (h : (PreT.{w} n 0 0).P q z) :
    (PreS.{w} n 0 n).P q z :=
  match h with
  | .inl h0 => .inl h0
  | .inr (.inl ⟨p, ⟨c1, c2⟩, hm⟩) => .inr ⟨p, ⟨c1, c2, .inl c2⟩, hm⟩
  | .inr (.inr ⟨_, ⟨_, _, e⟩, _⟩) => e.elim (fun h => absurd h (Nat.not_lt_zero _)) (fun ⟨_, h⟩ => absurd h (Nat.not_lt_zero _))

section filt

variable (Kw : ClW.{w}) {X : SSet.{w}} (hQ : Quasi X)

include Kw hQ in
theorem rowS {m : Nat} (F0 : PMap (A0.{w} (n := m + 1)) X) {b : Nat} (hb : b < m + 1) :
    ∀ a, a ≤ b → Ext A0 F0 (PreS.{w} (m + 1) 0 b) → Ext A0 F0 (PreS.{w} (m + 1) a b)
  | 0, _, h => h
  | a + 1, ha, h => stepS Kw hQ F0 (a := a) (b := b) (Nat.le_of_succ_le ha) hb next_a
      (rowS F0 hb a (Nat.le_of_succ_le ha) h)

include Kw hQ in
theorem allS' {m : Nat} (F0 : PMap (A0.{w} (n := m + 1)) X) :
    ∀ b, b ≤ m + 1 → Ext A0 F0 (PreS.{w} (m + 1) 0 b)
  | 0, _ => ext_base (fun _ z h => preS_base z h)
  | b + 1, hb => stepS Kw hQ F0 (a := b) (b := b) (Nat.le_refl b) (Nat.lt_of_succ_le hb) next_b
      (rowS Kw hQ F0 (Nat.lt_of_succ_le hb) b (Nat.le_refl b) (allS' F0 b (Nat.le_of_succ_le hb)))

include Kw hQ in
theorem allS : ∀ (n : Nat) (F0 : PMap (A0.{w} (n := n)) X), Ext A0 F0 (PreS.{w} n 0 n)
  | 0, _ => ext_base (fun _ z h => preS_base z h)
  | m + 1, F0 => allS' Kw hQ F0 (m + 1) (Nat.le_refl _)

include Kw hQ in
theorem rowT {n : Nat} (F0 : PMap (A0.{w} (n := n)) X) {b : Nat} (hb : b ≤ n) :
    ∀ a, a ≤ b → Ext A0 F0 (PreT.{w} n 0 b) → Ext A0 F0 (PreT.{w} n a b)
  | 0, _, h => h
  | a + 1, ha, h => stepT Kw hQ F0 (a := a) (b := b) (Nat.le_of_succ_le ha) hb next_a
      (rowT F0 hb a (Nat.le_of_succ_le ha) h)

include Kw hQ in
theorem allT {n : Nat} (F0 : PMap (A0.{w} (n := n)) X) :
    ∀ b, b ≤ n + 1 → Ext A0 F0 (PreT.{w} n 0 b)
  | 0, _ => ext_mono (fun _ z h => preT_base z h) (allS Kw hQ n F0)
  | b + 1, hb => stepT Kw hQ F0 (a := b) (b := b) (Nat.le_refl b) (Nat.le_of_succ_le_succ hb) next_b
      (rowT Kw hQ F0 (Nat.le_of_succ_le_succ hb) b (Nat.le_refl b) (allT F0 b (Nat.le_of_succ_le hb)))

end filt

/-- the whole prism -/
def sTop (B : SSet.{w}) : Sub B where
  P _ _ := True
  P_eqv _ {_ _} _ _ := trivial
  P_map _ _ _ := trivial

/-- Joyal (Rezk 78.5): Lambda^2_1 x Delta^n ∪ Delta^2 x ∂Delta^n ⊂ Delta^2 x Delta^n is inner anodyne,
    in the form: a quasi-category X extends every map from the first to the second -/
theorem prism_ext (Kw : ClW.{w}) {X : SSet.{w}} (hQ : Quasi X) {n : Nat} (F0 : PMap (A0.{w} (n := n)) X) :
    ∃ φ : PNat (Pr.{w} n) X, ∀ q (z : ((Pr.{w} n).obj (q : Nat)).car) (h0 : (A0.{w} (n := n)).P q z),
      (X.obj (q : Nat)).eqv (φ.app q z) (F0.app q z h0) :=
  match ext_mono (S' := sTop (Pr.{w} n)) (fun _ z _ => cover z) (allT Kw hQ F0 (n + 1) (Nat.le_refl _)) with
  | ⟨G, hG⟩ => ⟨{
      app := fun q z => G.app q z trivial
      app_eqv := fun q {_ _} e => G.app_eqv q e trivial trivial
      nat := fun {_ _} g z => (X.obj _).trans (G.app_eqv _ (((Pr.{w} n).obj _).refl _) _ _) (G.nat g z trivial) },
    fun q z h0 => hG q z h0 trivial⟩

end IC

end Found

#print axioms Found.IC.le_mxv
#print axioms Found.IC.mxv_le
#print axioms Found.IC.cover
#print axioms Found.IC.allS
#print axioms Found.IC.allT
#print axioms Found.IC.prism_ext
#print axioms Found.IC.sel_lo
#print axioms Found.IC.sel_le
#print axioms Found.IC.mx2_gt
#print axioms Found.IC.mx2_ge
#print axioms Found.IC.le_mx2_l
#print axioms Found.IC.le_mx2_r
#print axioms Found.IC.mx2_le
#print axioms Found.IC.before
#print axioms Found.IC.ext_mono
#print axioms Found.IC.ext_base
#print axioms Found.IC.preS_base
#print axioms Found.IC.preT_base
#print axioms Found.IC.rowS
#print axioms Found.IC.allS'
#print axioms Found.IC.rowT
