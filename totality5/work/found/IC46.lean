/-
  T153 ((infinity,1)-categories), part 46. found/IC46 — the
  infinity-category of spaces: S = N^hc(Kan) is a quasi-category (inside the
  classical point).  The filler of an inner horn Lambda^N_k (N = n+2) has
  vertices Xv, maps phi_ab given by the faces when (a, b) /= (0, N) and by the
  extension of the open box (IC45) when (a, b) = (0, N); its unit and
  composition laws follow from those of the faces (desc_comp) and from the
  box values; its faces are the faces of the horn (cm_face_out/in).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC45

namespace Found

namespace IC

open Simp

universe w

theorem castS_self {A : SSet.{w}} (e : A = A) {q : Nat} (x : (A.obj (q : Nat)).car) : castS e x = x := by
  cases e; rfl

section fill

variable {n k : Nat} (h : Horn (SpS.{w}) n k) (hk0 : 0 < k) (hk : k < n + 2) (Kw : ClW.{w}) (Kc : CP.Classical')

/-- the chosen extension of the open box -/
def PhiB : PNat (SProd (Simp.{w} 1) (BoxB h)) (Xv h (n + 2)) := Kw.ch _ (box_ext h hk0 hk Kw Kc)

theorem phiB_spec {q : Nat} (z : ((SProd (Simp.{w} 1) (BoxB h)).obj (q : Nat)).car) (hz : (LA1e (BoxA h)).P q z) :
    ((Xv h (n + 2)).obj (q : Nat)).eqv ((PhiB h hk0 hk Kw Kc).app q z) ((boxMap h hk0 hk Kw).app q z hz) :=
  Kw.ch_spec _ (box_ext h hk0 hk Kw Kc) q z hz

/-- a value on (0, N) given by a face lies on the box -/
theorem desc_box {q : Nat} {c : Nat → DHom q 1} {x : ((Xv h 0).obj (q : Nat)).car}
    {y : ((Xv h (n + 2)).obj (q : Nat)).car} (d : Desc h hk0 hk 0 (n + 2) q c x y) :
    (BoxA h).P q (⟨c⟩, x) :=
  match d with
  | ⟨s, _, _, hs, hsk, _, _, ea, eb, hz, _⟩ =>
    have h1 : 0 < s := match s, ea with
      | 0, ea => absurd ea (sk_ne 0 _)
      | _ + 1, _ => Nat.succ_pos _
    have h2 : s < n + 2 := Nat.lt_of_le_of_ne hs (fun e => sk_ne s _ (eb.trans e.symm))
    ⟨s, h1, h2, hsk, .inl (hz h1 h2)⟩

/-- PhiB agrees with every box value -/
theorem phiB_box {q : Nat} {c : Nat → DHom q 1} {x : ((Xv h 0).obj (q : Nat)).car}
    {y : ((Xv h (n + 2)).obj (q : Nat)).car} (hb : BoxCan h hk0 hk q c x y) :
    ((Xv h (n + 2)).obj (q : Nat)).eqv ((PhiB h hk0 hk Kw Kc).app q (⟨c k⟩, (⟨c⟩, x))) y :=
  have hz : (LA1e (BoxA h)).P q (⟨c k⟩, (⟨c⟩, x)) := match hb with
    | .inl d => .inr (desc_box h hk0 hk d)
    | .inr ⟨t, h1, h2, h3, _, _, _⟩ => match eq_or_ne' t k with
      | .inl e => .inl (fun r hr e0 => by
          subst e
          rw [h3 r hr] at e0
          exact Nat.noConfusion e0)
      | .inr ne => .inr ⟨t, h1, h2, ne, .inr h3⟩
  ((Xv h (n + 2)).obj (q : Nat)).trans (phiB_spec h hk0 hk Kw Kc _ hz)
    (boxCan_unique h hk0 hk (boxMap_spec h hk0 hk Kw _ hz)
      (boxCan_eqv h hk0 hk (fun t _ _ r _ => (ins_full k c t r).symm) (((Xv h 0).obj _).refl _)
        (((Xv h (n + 2)).obj _).refl _) hb))

/-- the values of the filler -/
def CanS (a b q : Nat) (c : Nat → DHom q 1) (x : ((Xv h a).obj (q : Nat)).car) (y : ((Xv h b).obj (q : Nat)).car) :
    Prop :=
  Desc h hk0 hk a b q c x y ∨ ∃ (ea : a = 0) (eb : b = n + 2), ((Xv h b).obj (q : Nat)).eqv y
    (castS (congrArg (Xv h) eb.symm) ((PhiB h hk0 hk Kw Kc).app q (⟨c k⟩, (⟨c⟩, castS (congrArg (Xv h) ea) x))))

theorem canS_ex {a b : Nat} (hab : a ≤ b) (hb : b ≤ n + 2) {q : Nat} (c : Nat → DHom q 1)
    (x : ((Xv h a).obj (q : Nat)).car) : ∃ y, CanS h hk0 hk Kw Kc a b q c x y :=
  match Nat.lt_or_ge 0 a, Nat.lt_or_ge b (n + 2) with
  | .inl ha, _ => match desc_ex h hk0 hk hab hb (.inl ha) c x with | ⟨y, d⟩ => ⟨y, .inl d⟩
  | _, .inl hb' => match desc_ex h hk0 hk hab hb (.inr hb') c x with | ⟨y, d⟩ => ⟨y, .inl d⟩
  | .inr ha, .inr hb' => ⟨_, .inr ⟨Nat.eq_zero_of_le_zero ha, Nat.le_antisymm hb hb', ((Xv h b).obj (q : Nat)).refl _⟩⟩

theorem canS_unique {a b q : Nat} {c : Nat → DHom q 1} {x : ((Xv h a).obj (q : Nat)).car}
    {y y' : ((Xv h b).obj (q : Nat)).car} (hy : CanS h hk0 hk Kw Kc a b q c x y)
    (hy' : CanS h hk0 hk Kw Kc a b q c x y') : ((Xv h b).obj (q : Nat)).eqv y y' :=
  match hy, hy' with
  | .inl d, .inl d' => desc_unique h hk0 hk d d'
  | .inl d, .inr ⟨ea, eb, hv⟩ => by
    subst ea; subst eb
    exact ((Xv h (n + 2)).obj (q : Nat)).symm (((Xv h (n + 2)).obj (q : Nat)).trans hv
      (phiB_box h hk0 hk Kw Kc (.inl d)))
  | .inr ⟨ea, eb, hv⟩, .inl d => by
    subst ea; subst eb
    exact ((Xv h (n + 2)).obj (q : Nat)).trans hv (phiB_box h hk0 hk Kw Kc (.inl d))
  | .inr ⟨ea, eb, hv⟩, .inr ⟨_, _, hv'⟩ => by
    subst ea; subst eb
    exact ((Xv h (n + 2)).obj (q : Nat)).trans hv (((Xv h (n + 2)).obj (q : Nat)).symm hv')

theorem canS_eqv {a b q : Nat} {c c' : Nat → DHom q 1} {x x' : ((Xv h a).obj (q : Nat)).car}
    {y : ((Xv h b).obj (q : Nat)).car} (hc : CEq a b c c') (hx : ((Xv h a).obj (q : Nat)).eqv x x')
    (hy : CanS h hk0 hk Kw Kc a b q c x y) : CanS h hk0 hk Kw Kc a b q c' x' y :=
  match hy with
  | .inl d => .inl (desc_eqv h hk0 hk hc hx (((Xv h b).obj (q : Nat)).refl _) d)
  | .inr ⟨ea, eb, hv⟩ => by
    subst ea; subst eb
    exact .inr ⟨rfl, rfl, ((Xv h (n + 2)).obj (q : Nat)).trans hv ((PhiB h hk0 hk Kw Kc).app_eqv q
      ⟨fun r hr => hc k hk0 hk r hr, fun t h1 h2 _ r hr => hc t h1 h2 r hr, hx⟩)⟩

theorem canS_mp {a b q' q : Nat} (g : DHom q' q) {c : Nat → DHom q 1} {x : ((Xv h a).obj (q : Nat)).car}
    {y : ((Xv h b).obj (q : Nat)).car} (hy : CanS h hk0 hk Kw Kc a b q c x y) :
    CanS h hk0 hk Kw Kc a b q' (fun u => dComp g (c u)) (mp (Xv h a) g x) (mp (Xv h b) g y) :=
  match hy with
  | .inl d => .inl (desc_mp h hk0 hk g d)
  | .inr ⟨ea, eb, hv⟩ => by
    subst ea; subst eb
    exact .inr ⟨rfl, rfl, ((Xv h (n + 2)).obj (q' : Nat)).trans (mp_eqv (Xv h (n + 2)) g hv)
      (((Xv h (n + 2)).obj (q' : Nat)).symm ((PhiB h hk0 hk Kw Kc).nat g (⟨c k⟩, (⟨c⟩, x))))⟩

/-- the maps of the filler -/
def PhiS (a b : Nat) (hab : a ≤ b) (hb : b ≤ n + 2) : PNat (SProd (CubeS.{w} a b) (Xv h a)) (Xv h b) where
  app q z := Kw.ch (CanS h hk0 hk Kw Kc a b q z.1.down z.2) (canS_ex h hk0 hk Kw Kc hab hb z.1.down z.2)
  app_eqv _ {z z'} e := canS_unique h hk0 hk Kw Kc
    (canS_eqv h hk0 hk Kw Kc e.1 e.2 (Kw.ch_spec _ (canS_ex h hk0 hk Kw Kc hab hb z.1.down z.2)))
    (Kw.ch_spec _ (canS_ex h hk0 hk Kw Kc hab hb z'.1.down z'.2))
  nat {_ _} g z := canS_unique h hk0 hk Kw Kc
    (Kw.ch_spec _ (canS_ex h hk0 hk Kw Kc hab hb (fun u => dComp g (z.1.down u)) (mp (Xv h a) g z.2)))
    (canS_mp h hk0 hk Kw Kc g (Kw.ch_spec _ (canS_ex h hk0 hk Kw Kc hab hb z.1.down z.2)))

theorem phiS_spec {a b : Nat} (hab : a ≤ b) (hb : b ≤ n + 2) {q : Nat} (c : Nat → DHom q 1)
    (x : ((Xv h a).obj (q : Nat)).car) :
    CanS h hk0 hk Kw Kc a b q c x ((PhiS h hk0 hk Kw Kc a b hab hb).app q (⟨c⟩, x)) :=
  Kw.ch_spec _ (canS_ex h hk0 hk Kw Kc hab hb c x)

/-- a value of phi_aa is the identity -/
theorem desc_unit {a q : Nat} {c : Nat → DHom q 1} {x : ((Xv h a).obj (q : Nat)).car}
    {y : ((Xv h a).obj (q : Nat)).car} (d : Desc h hk0 hk a a q c x y) : ((Xv h a).obj (q : Nat)).eqv y x :=
  match d with
  | ⟨s, a1, b1, hs, hsk, h1, h2, ea, eb, _, hv⟩ => by
    have e : b1 = a1 := sk_inj (eb.trans ea.symm)
    subst e; subst ea
    have m := (yF h hk0 hk s hs hsk).unit b1 h2 q ⟨fun u => c (sk s u)⟩ x
    have e2 : Dval h hk0 hk s hs hsk h1 h2 rfl eb c x =
        ((yF h hk0 hk s hs hsk).φ b1 b1 h1 h2).app q (⟨fun u => c (sk s u)⟩, x) := castS_self _ _
    rw [e2] at hv
    exact ((Xv h (sk s b1)).obj (q : Nat)).trans hv m

theorem kanXv : ∀ v, v ≤ n + 2 → Kan (Xv h v)
  | 0, _ => (hx h (n + 2)).kan 0 (Nat.zero_le _)
  | v + 1, hv => (hx h 0).kan v (Nat.le_of_succ_le_succ hv)

theorem phiS_comp (a t b : Nat) (hat : a < t) (htb : t < b) (hb : b ≤ n + 2) (q : Nat)
    (c : Nat → DHom q 1) (x : ((Xv h a).obj (q : Nat)).car) (hc : ∀ r, r ≤ q → (c t).f r = 1) :
    ((Xv h b).obj (q : Nat)).eqv
      ((PhiS h hk0 hk Kw Kc a b (Nat.le_of_lt (Nat.lt_trans hat htb)) hb).app q (⟨c⟩, x))
      ((PhiS h hk0 hk Kw Kc t b (Nat.le_of_lt htb) hb).app q
        (⟨c⟩, (PhiS h hk0 hk Kw Kc a t (Nat.le_of_lt hat) (Nat.le_trans (Nat.le_of_lt htb) hb)).app q (⟨c⟩, x))) :=
  have htn : t < n + 2 := Nat.lt_of_lt_of_le htb hb
  have d1 : Desc h hk0 hk a t q c x
      ((PhiS h hk0 hk Kw Kc a t (Nat.le_of_lt hat) (Nat.le_trans (Nat.le_of_lt htb) hb)).app q (⟨c⟩, x)) :=
    match phiS_spec h hk0 hk Kw Kc (Nat.le_of_lt hat) (Nat.le_trans (Nat.le_of_lt htb) hb) c x with
    | .inl d => d
    | .inr ⟨_, et, _⟩ => absurd et (ne_of_lt' htn)
  have d2 : Desc h hk0 hk t b q c
      ((PhiS h hk0 hk Kw Kc a t (Nat.le_of_lt hat) (Nat.le_trans (Nat.le_of_lt htb) hb)).app q (⟨c⟩, x))
      ((PhiS h hk0 hk Kw Kc t b (Nat.le_of_lt htb) hb).app q
        (⟨c⟩, (PhiS h hk0 hk Kw Kc a t (Nat.le_of_lt hat) (Nat.le_trans (Nat.le_of_lt htb) hb)).app q (⟨c⟩, x))) :=
    match phiS_spec h hk0 hk Kw Kc (Nat.le_of_lt htb) hb c _ with
    | .inl d => d
    | .inr ⟨et, _, _⟩ => absurd et (fun e => ne_of_lt' (Nat.lt_of_le_of_lt (Nat.zero_le a) hat) e.symm)
  match phiS_spec h hk0 hk Kw Kc (Nat.le_of_lt (Nat.lt_trans hat htb)) hb c x with
  | .inl d => desc_comp h hk0 hk hat htb hc d d1 d2
  | .inr ⟨ea, eb, hv⟩ => by
    subst ea; subst eb
    exact ((Xv h (n + 2)).obj (q : Nat)).trans hv
      (phiB_box h hk0 hk Kw Kc (.inr ⟨t, hat, htb, hc, _, d1, d2⟩))

/-- the filler of the inner horn -/
def sFill : SpX.{w} (n + 2) where
  X := Xv h
  kan := kanXv h
  φ a b hab hb := PhiS h hk0 hk Kw Kc a b hab hb
  unit a ha _ c x := match phiS_spec h hk0 hk Kw Kc (Nat.le_refl a) ha c.down x with
    | .inl d => desc_unit h hk0 hk d
    | .inr ⟨ea, eb, _⟩ => absurd (ea.symm.trans eb) (fun e => Nat.noConfusion e)
  comp a t b hat htb hb q c x hc := phiS_comp h hk0 hk Kw Kc a t b hat htb hb q c.down x hc

/-- the faces of the filler are the normal forms of the horn faces -/
theorem sFill_face (i : Nat) (hi : i ≤ n + 2) (hik : i ≠ k) :
    SpEq (pbS (face (n + 1) i) (sFill h hk0 hk Kw Kc)) (yF h hk0 hk i hi hik) :=
  ⟨fun _ _ => rfl, fun a b hab hb q C x =>
    canS_unique h hk0 hk Kw Kc (phiS_spec h hk0 hk Kw Kc (dmono (face (n + 1) i) hab hb) ((face (n + 1) i).bound b hb) _ x)
      (.inl ⟨i, a, b, hi, hik, hab, hb, rfl, rfl, fun _ _ _ hr => cm_face_out i a b C.down hr,
        ((yF h hk0 hk i hi hik).φ a b hab hb).app_eqv q
          ⟨fun _ h1 h2 _ hr => (cm_face_in i h1 h2 C.down hr).symm, ((Xv h (sk i a)).obj (q : Nat)).refl x⟩⟩)⟩

theorem sFill_fills : Fills h (sFill h hk0 hk Kw Kc) :=
  fun i hi hik => spEq_trans (sFill_face h hk0 hk Kw Kc i hi hik) (spEq_symm (yF_eq h hk0 hk i hi hik))

end fill

/-- the infinity-category of spaces: S = N^hc(Kan) is a quasi-category -/
theorem sp_quasi (Kw : ClW.{w}) (Kc : CP.Classical') : Quasi (SpS.{w}) :=
  fun _ _ hk0 hk h => ⟨sFill h hk0 hk Kw Kc, sFill_fills h hk0 hk Kw Kc⟩

end IC

end Found

#print axioms Found.IC.castS_self
#print axioms Found.IC.desc_box
#print axioms Found.IC.phiB_box
#print axioms Found.IC.canS_unique
#print axioms Found.IC.canS_eqv
#print axioms Found.IC.canS_mp
#print axioms Found.IC.PhiS
#print axioms Found.IC.desc_unit
#print axioms Found.IC.phiS_comp
#print axioms Found.IC.sFill
#print axioms Found.IC.sFill_face
#print axioms Found.IC.sFill_fills
#print axioms Found.IC.sp_quasi
#print axioms Found.IC.phiB_spec
#print axioms Found.IC.canS_ex
#print axioms Found.IC.phiS_spec
#print axioms Found.IC.kanXv
