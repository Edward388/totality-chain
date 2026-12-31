/-
  T153 ((infinity,1)-categories), part 45. found/IC45 — inner horns of
  S = N^hc(Kan), V: the open box.  The missing map phi_(0,N) (N = n+2) is
  known on the faces c_s = 0 (s /= k, from face s of the horn) and c_t = 1
  (all t, the composite of phi_tN and phi_0t).  Splitting off the
  coordinate k, this is the subcomplex {1} x B ∪ Delta^1 x A of
  Delta^1 x B with B = (cube without k) x Xv 0 and A = (boundary) x Xv 0;
  the box values glue to a partial map (BoxCan, unique), which extends to
  Delta^1 x B because Xv N is a Kan complex (IC37).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC44

namespace Found

namespace IC

open Simp

universe w

/-! ## the cube with coordinate k split off -/

/-- the cube (Delta^1)^(a,b) without the coordinate k -/
def CubeK (a b k : Nat) : SSet.{w} where
  obj := fun (q : Nat) => ⟨ULift.{w} (Nat → DHom q 1),
    fun c c' => ∀ t, a < t → t < b → t ≠ k → ∀ r, r ≤ q → (c.down t).f r = (c'.down t).f r,
    fun _ _ _ _ _ _ _ => rfl, fun h t h1 h2 h3 r hr => (h t h1 h2 h3 r hr).symm,
    fun h h' t h1 h2 h3 r hr => (h t h1 h2 h3 r hr).trans (h' t h1 h2 h3 r hr)⟩
  map g c := ⟨fun t => dComp g (c.down t)⟩
  map_eqv {_ _} g {_ _} h := fun t h1 h2 h3 r hr => h t h1 h2 h3 _ (g.bound r hr)
  map_resp {_ _ _ _} c e := fun t _ _ _ r hr => congrArg (c.down t).f (e r hr)
  map_id _ _ := fun _ _ _ _ _ _ => rfl
  map_comp _ _ _ := fun _ _ _ _ _ _ => rfl

/-- insert the coordinate k -/
def insC (k : Nat) {q : Nat} (u : DHom q 1) (c : Nat → DHom q 1) (t : Nat) : DHom q 1 :=
  cond (gtb k t) (c t) (cond (gtb t k) (c t) u)

theorem ins_k (k : Nat) {q : Nat} (u : DHom q 1) (c : Nat → DHom q 1) : insC k u c k = u := by
  show cond (gtb k k) (c k) (cond (gtb k k) (c k) u) = u
  rw [le_gtb k k (Nat.le_refl k)]; rfl

theorem ins_ne {k t : Nat} (ht : t ≠ k) {q : Nat} (u : DHom q 1) (c : Nat → DHom q 1) : insC k u c t = c t := by
  show cond (gtb k t) (c t) (cond (gtb t k) (c t) u) = c t
  exact match Nat.lt_or_ge t k with
  | .inl hl => by rw [lt_gtb k t hl]; rfl
  | .inr hg => by
    rw [le_gtb k t hg, lt_gtb t k (Nat.lt_of_le_of_ne hg (fun e => ht e.symm))]; rfl

theorem ins_full (k : Nat) {q : Nat} (c : Nat → DHom q 1) (t : Nat) : ∀ r, (insC k (c k) c t).f r = (c t).f r :=
  fun r => match eq_or_ne' t k with
  | .inl e => by subst e; rw [ins_k]
  | .inr ne => by rw [ins_ne ne]

theorem ins_eqv {a b k q : Nat} {u u' : DHom q 1} {c c' : Nat → DHom q 1} (hu : ∀ r, r ≤ q → u.f r = u'.f r)
    (hc : ∀ t, a < t → t < b → t ≠ k → ∀ r, r ≤ q → (c t).f r = (c' t).f r) :
    CEq a b (insC k u c) (insC k u' c') :=
  fun t h1 h2 r hr => match eq_or_ne' t k with
  | .inl e => by subst e; rw [ins_k, ins_k]; exact hu r hr
  | .inr ne => by rw [ins_ne ne, ins_ne ne]; exact hc t h1 h2 ne r hr

theorem ins_mp (k : Nat) {q' q : Nat} (g : DHom q' q) (u : DHom q 1) (c : Nat → DHom q 1) (t : Nat) :
    ∀ r, (insC k (dComp g u) (fun s => dComp g (c s)) t).f r = (dComp g (insC k u c t)).f r :=
  fun r => match eq_or_ne' t k with
  | .inl e => by subst e; rw [ins_k, ins_k]
  | .inr ne => by rw [ins_ne ne, ins_ne ne]

section box

variable {n k : Nat} (h : Horn (SpS.{w}) n k) (hk0 : 0 < k) (hk : k < n + 2)

/-- B = (cube without k) x Xv 0 -/
abbrev BoxB : SSet.{w} := SProd (CubeK.{w} 0 (n + 2) k) (Xv h 0)

/-- A = (boundary of the cube without k) x Xv 0 -/
def BoxA : Sub (BoxB h) where
  P q z := ∃ t, 0 < t ∧ t < n + 2 ∧ t ≠ k ∧
    ((∀ r, r ≤ q → (z.1.down t).f r = 0) ∨ (∀ r, r ≤ q → (z.1.down t).f r = 1))
  P_eqv _ {_ _} e hz := match hz with
    | ⟨t, h1, h2, h3, hv⟩ => ⟨t, h1, h2, h3, hv.elim
        (fun h0 => .inl (fun r hr => (e.1 t h1 h2 h3 r hr).symm.trans (h0 r hr)))
        (fun h1' => .inr (fun r hr => (e.1 t h1 h2 h3 r hr).symm.trans (h1' r hr)))⟩
  P_map g _ hz := match hz with
    | ⟨t, h1, h2, h3, hv⟩ => ⟨t, h1, h2, h3, hv.elim (fun h0 => .inl (fun r hr => h0 _ (g.bound r hr)))
        (fun h1' => .inr (fun r hr => h1' _ (g.bound r hr)))⟩

/-- the values on the open box -/
def BoxCan (q : Nat) (C : Nat → DHom q 1) (x : ((Xv h 0).obj (q : Nat)).car) (y : ((Xv h (n + 2)).obj (q : Nat)).car) :
    Prop :=
  Desc h hk0 hk 0 (n + 2) q C x y ∨ ∃ t, 0 < t ∧ t < n + 2 ∧ (∀ r, r ≤ q → (C t).f r = 1) ∧
    ∃ y1, Desc h hk0 hk 0 t q C x y1 ∧ Desc h hk0 hk t (n + 2) q C y1 y

theorem ceq_sub {a b a' b' q : Nat} {c c' : Nat → DHom q 1} (hc : CEq a b c c') (ha : a ≤ a') (hb : b' ≤ b) :
    CEq a' b' c c' :=
  fun t h1 h2 r hr => hc t (Nat.lt_of_le_of_lt ha h1) (Nat.lt_of_lt_of_le h2 hb) r hr

theorem boxCan_eqv {q : Nat} {C C' : Nat → DHom q 1} {x x' : ((Xv h 0).obj (q : Nat)).car}
    {y y' : ((Xv h (n + 2)).obj (q : Nat)).car} (hc : CEq 0 (n + 2) C C') (hx : ((Xv h 0).obj (q : Nat)).eqv x x')
    (hy : ((Xv h (n + 2)).obj (q : Nat)).eqv y y') (hb : BoxCan h hk0 hk q C x y) : BoxCan h hk0 hk q C' x' y' :=
  hb.elim (fun hd => .inl (desc_eqv h hk0 hk hc hx hy hd))
    (fun ⟨t, h1, h2, h3, y1, d1, d2⟩ => .inr ⟨t, h1, h2, fun r hr => (hc t h1 h2 r hr).symm.trans (h3 r hr), y1,
      desc_eqv h hk0 hk (ceq_sub hc (Nat.le_refl 0) (Nat.le_of_lt h2)) hx (((Xv h t).obj (q : Nat)).refl _) d1,
      desc_eqv h hk0 hk (ceq_sub hc (Nat.zero_le t) (Nat.le_refl _)) (((Xv h t).obj (q : Nat)).refl _) hy d2⟩)

theorem boxCan_mp {q' q : Nat} (g : DHom q' q) {C : Nat → DHom q 1} {x : ((Xv h 0).obj (q : Nat)).car}
    {y : ((Xv h (n + 2)).obj (q : Nat)).car} (hb : BoxCan h hk0 hk q C x y) :
    BoxCan h hk0 hk q' (fun t => dComp g (C t)) (mp (Xv h 0) g x) (mp (Xv h (n + 2)) g y) :=
  hb.elim (fun hd => .inl (desc_mp h hk0 hk g hd))
    (fun ⟨t, h1, h2, h3, y1, d1, d2⟩ => .inr ⟨t, h1, h2, fun r hr => h3 _ (g.bound r hr), mp (Xv h t) g y1,
      desc_mp h hk0 hk g d1, desc_mp h hk0 hk g d2⟩)

/-- composites along two coordinates agree -/
theorem two_ones {q : Nat} {C : Nat → DHom q 1} {x : ((Xv h 0).obj (q : Nat)).car} {t t' : Nat}
    (h1 : 0 < t) (hl : t < t') (h2 : t' < n + 2) (o1 : ∀ r, r ≤ q → (C t).f r = 1) (o2 : ∀ r, r ≤ q → (C t').f r = 1)
    {y1 : ((Xv h t).obj (q : Nat)).car} {y : ((Xv h (n + 2)).obj (q : Nat)).car}
    {y1' : ((Xv h t').obj (q : Nat)).car} {y' : ((Xv h (n + 2)).obj (q : Nat)).car}
    (d1 : Desc h hk0 hk 0 t q C x y1) (d2 : Desc h hk0 hk t (n + 2) q C y1 y)
    (d1' : Desc h hk0 hk 0 t' q C x y1') (d2' : Desc h hk0 hk t' (n + 2) q C y1' y') :
    ((Xv h (n + 2)).obj (q : Nat)).eqv y y' :=
  match desc_ex h hk0 hk (Nat.le_of_lt hl) (Nat.le_of_lt h2) (.inl h1) C y1 with
  | ⟨z, dz⟩ => match desc_ex h hk0 hk (Nat.le_of_lt h2) (Nat.le_refl _) (.inl (Nat.lt_trans h1 hl)) C z with
    | ⟨w, dw⟩ =>
      have e1 : ((Xv h t').obj (q : Nat)).eqv y1' z := desc_comp h hk0 hk h1 hl o1 d1' d1 dz
      have e2 : ((Xv h (n + 2)).obj (q : Nat)).eqv y w := desc_comp h hk0 hk hl h2 o2 d2 dz dw
      have d2'' : Desc h hk0 hk t' (n + 2) q C z y' :=
        desc_eqv h hk0 hk (fun _ _ _ _ _ => rfl) e1 (((Xv h (n + 2)).obj (q : Nat)).refl _) d2'
      ((Xv h (n + 2)).obj (q : Nat)).trans e2 (desc_unique h hk0 hk dw d2'')

theorem boxCan_unique {q : Nat} {C : Nat → DHom q 1} {x : ((Xv h 0).obj (q : Nat)).car}
    {y y' : ((Xv h (n + 2)).obj (q : Nat)).car} (hb : BoxCan h hk0 hk q C x y) (hb' : BoxCan h hk0 hk q C x y') :
    ((Xv h (n + 2)).obj (q : Nat)).eqv y y' :=
  match hb, hb' with
  | .inl d, .inl d' => desc_unique h hk0 hk d d'
  | .inl d, .inr ⟨t, h1, h2, h3, y1, d1, d2⟩ => desc_comp h hk0 hk h1 h2 h3 d d1 d2
  | .inr ⟨t, h1, h2, h3, y1, d1, d2⟩, .inl d =>
    ((Xv h (n + 2)).obj (q : Nat)).symm (desc_comp h hk0 hk h1 h2 h3 d d1 d2)
  | .inr ⟨t, h1, h2, h3, y1, d1, d2⟩, .inr ⟨t', h1', h2', h3', y1', d1', d2'⟩ =>
    match Nat.lt_or_ge t t' with
    | .inl hl => two_ones h hk0 hk h1 hl h2' h3 h3' d1 d2 d1' d2'
    | .inr hg => match Nat.lt_or_ge t' t with
      | .inl hl => ((Xv h (n + 2)).obj (q : Nat)).symm (two_ones h hk0 hk h1' hl h2 h3' h3 d1' d2' d1 d2)
      | .inr hg' => by
        have e : t = t' := Nat.le_antisymm hg' hg
        subst e
        have e1 := desc_unique h hk0 hk d1 d1'
        exact desc_unique h hk0 hk d2
          (desc_eqv h hk0 hk (fun _ _ _ _ _ => rfl) (((Xv h t).obj (q : Nat)).symm e1)
            (((Xv h (n + 2)).obj (q : Nat)).refl _) d2')

/-- the face of the cube where coordinate t vanishes is described by face t -/
theorem desc_zero {q : Nat} {C : Nat → DHom q 1} (x : ((Xv h 0).obj (q : Nat)).car) {t : Nat}
    (h1 : 0 < t) (h2 : t < n + 2) (htk : t ≠ k) (h0 : ∀ r, r ≤ q → (C t).f r = 0) :
    ∃ y, Desc h hk0 hk 0 (n + 2) q C x y :=
  ⟨_, t, 0, n + 1, Nat.le_of_lt h2, htk, Nat.zero_le _, Nat.le_refl _, sk_lt h1, sk_ge (Nat.le_of_lt_succ h2),
    fun _ _ => h0, ((Xv h (n + 2)).obj (q : Nat)).refl _⟩

theorem boxCan_ex {q : Nat} (z : ((SProd (Simp.{w} 1) (BoxB h)).obj (q : Nat)).car) (hz : (LA1e (BoxA h)).P q z) :
    ∃ y, BoxCan h hk0 hk q (insC k z.1.down z.2.1.down) z.2.2 y :=
  have one : ∀ t, 0 < t → t < n + 2 → (∀ r, r ≤ q → (insC k z.1.down z.2.1.down t).f r = 1) →
      ∃ y, BoxCan h hk0 hk q (insC k z.1.down z.2.1.down) z.2.2 y := fun t h1 h2 h3 =>
    match desc_ex h hk0 hk (Nat.zero_le t) (Nat.le_of_lt h2) (.inr h2) (insC k z.1.down z.2.1.down) z.2.2 with
    | ⟨y1, d1⟩ => match desc_ex h hk0 hk (Nat.le_of_lt h2) (Nat.le_refl _) (.inl h1) (insC k z.1.down z.2.1.down) y1 with
      | ⟨y, d2⟩ => ⟨y, .inr ⟨t, h1, h2, h3, y1, d1, d2⟩⟩
  match hz with
  | .inl hl => one k hk0 hk (fun r hr => by
      rw [ins_k]
      exact match Nat.lt_or_ge (z.1.down.f r) 1 with
        | .inl h0 => absurd (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)) (hl r hr)
        | .inr h1 => Nat.le_antisymm (z.1.down.bound r hr) h1)
  | .inr ⟨t, h1, h2, h3, hv⟩ => hv.elim
      (fun h0 => match desc_zero h hk0 hk z.2.2 h1 h2 h3 (C := insC k z.1.down z.2.1.down)
          (fun r hr => by rw [ins_ne h3]; exact h0 r hr) with
        | ⟨y, d⟩ => ⟨y, .inl d⟩)
      (fun h1' => one t h1 h2 (fun r hr => by rw [ins_ne h3]; exact h1' r hr))

/-- the box values as a partial map on {1} x B ∪ Delta^1 x A -/
def boxMap (Kw : ClW.{w}) : PMap (LA1e (BoxA h)) (Xv h (n + 2)) where
  app q z hz := Kw.ch (BoxCan h hk0 hk q (insC k z.1.down z.2.1.down) z.2.2) (boxCan_ex h hk0 hk z hz)
  app_eqv q {z z'} e hz hz' := boxCan_unique h hk0 hk
    (boxCan_eqv h hk0 hk (ins_eqv e.1 e.2.1) e.2.2 (((Xv h (n + 2)).obj (q : Nat)).refl _)
      (Kw.ch_spec _ (boxCan_ex h hk0 hk z hz)))
    (Kw.ch_spec _ (boxCan_ex h hk0 hk z' hz'))
  nat {_ _} g z hz := boxCan_unique h hk0 hk
    (Kw.ch_spec _ (boxCan_ex h hk0 hk _ ((LA1e (BoxA h)).P_map g z hz)))
    (boxCan_eqv h hk0 hk (fun t _ _ r _ => (ins_mp k g z.1.down z.2.1.down t r).symm)
      (((Xv h 0).obj _).refl _) (((Xv h (n + 2)).obj _).refl _)
      (boxCan_mp h hk0 hk g (Kw.ch_spec _ (boxCan_ex h hk0 hk z hz))))

theorem boxMap_spec (Kw : ClW.{w}) {q : Nat} (z : ((SProd (Simp.{w} 1) (BoxB h)).obj (q : Nat)).car)
    (hz : (LA1e (BoxA h)).P q z) :
    BoxCan h hk0 hk q (insC k z.1.down z.2.1.down) z.2.2 ((boxMap h hk0 hk Kw).app q z hz) :=
  Kw.ch_spec _ (boxCan_ex h hk0 hk z hz)

theorem kan_top : Kan (Xv h (n + 2)) := (hx h 0).kan (n + 1) (Nat.le_refl _)

/-- the open box extends (Xv N is a Kan complex) -/
theorem box_ext (Kw : ClW.{w}) (Kc : CP.Classical') :
    ∃ Φ : PNat (SProd (Simp.{w} 1) (BoxB h)) (Xv h (n + 2)), ∀ q z (hz : (LA1e (BoxA h)).P q z),
      ((Xv h (n + 2)).obj (q : Nat)).eqv (Φ.app q z) ((boxMap h hk0 hk Kw).app q z hz) :=
  lam1_exte Kw Kc (kan_top h) (BoxA h) (boxMap h hk0 hk Kw)

end box

end IC

end Found

#print axioms Found.IC.CubeK
#print axioms Found.IC.ins_eqv
#print axioms Found.IC.ins_mp
#print axioms Found.IC.boxCan_eqv
#print axioms Found.IC.boxCan_mp
#print axioms Found.IC.two_ones
#print axioms Found.IC.boxCan_unique
#print axioms Found.IC.boxCan_ex
#print axioms Found.IC.boxMap
#print axioms Found.IC.box_ext
#print axioms Found.IC.ins_k
#print axioms Found.IC.ins_ne
#print axioms Found.IC.ins_full
#print axioms Found.IC.ceq_sub
#print axioms Found.IC.desc_zero
#print axioms Found.IC.boxMap_spec
#print axioms Found.IC.kan_top
