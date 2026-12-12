/-
  T153 ((infinity,1)-categories), part 43. found/IC43 — inner horns of
  S = N^hc(Kan), III: face descriptions are unique.  Two faces s < s' = j+1
  describing phi_ab meet in the common face (vertices sk s (sk j v) =
  sk (j+1) (sk s v)), where the horn compatibility identifies them; the
  coordinates s and s' of the cube vanish by the conditions of the
  descriptions (two_core, dval_lt).  Hence any two face values agree
  (desc_unique).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC42

namespace Found

namespace IC

open Simp

universe w

theorem eq_or_ne' (u s : Nat) : u = s ∨ u ≠ s :=
  match Nat.lt_or_ge u s with
  | .inl h => .inr (ne_of_lt' h)
  | .inr h => match Nat.lt_or_ge s u with
    | .inl h' => .inr (fun e => ne_of_lt' h' e.symm)
    | .inr h' => .inl (Nat.le_antisymm h' h)

section uniq

variable {n k : Nat} (h : Horn (SpS.{w}) n k) (hk0 : 0 < k) (hk : k < n + 2)

/-- the common face of faces s and j + 1 (s <= j) -/
theorem two_core (s j : Nat) (hsj : s ≤ j) (hj : j ≤ n + 1) (hsk : s ≠ k) (hjk : j + 1 ≠ k)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ n) {q : Nat} (c : Nat → DHom q 1)
    (z1 : sk s a < s → s < sk s b → ∀ r, r ≤ q → (c s).f r = 0)
    (z2 : sk j a < j → j < sk j b → ∀ r, r ≤ q → (c (j + 1)).f r = 0)
    (x : ((Xv h (sk s (sk j a))).obj (q : Nat)).car) :
    ((Xv h (sk s (sk j b))).obj (q : Nat)).eqv
      (((yF h hk0 hk s (Nat.le_trans hsj (Nat.le_trans hj (Nat.le_succ _))) hsk).φ (sk j a) (sk j b)
        (sk_le_sk j hab) (Nat.le_trans (sk_le_succ j b) (Nat.succ_le_succ hb))).app q (⟨fun u => c (sk s u)⟩, x))
      (castS (congrArg (Xv h) (sk_sk hsj b))
        (((yF h hk0 hk (j + 1) (Nat.succ_le_succ hj) hjk).φ (sk s a) (sk s b)
          (sk_le_sk s hab) (Nat.le_trans (sk_le_succ s b) (Nat.succ_le_succ hb))).app q
          (⟨fun u => c (sk (j + 1) u)⟩, castS (congrArg (Xv h) (sk_sk hsj a)).symm x))) :=
  match ycompat h hk0 hk hsj hj hsk hjk with
  | ⟨E, HE⟩ =>
    let C2 : Nat → DHom q 1 := fun v => c (sk (j + 1) (sk s v))
    let x2 := castS (congrArg (Xv h) (sk_sk hsj a)).symm x
    have hh := HE a b hab hb q ⟨C2⟩ x2
    have ex : castS (E a (Nat.le_trans hab hb)) x2 = x := castS_back (congrArg (Xv h) (sk_sk hsj a)).symm x
    -- the cube of face j + 1
    have P1 : CEq (sk s a) (sk s b) (fun u => c (sk (j + 1) u)) (cm (face n s) a b C2) :=
      fun u hu1 hu2 r hr => match eq_or_ne' u s with
        | .inl e => by
          subst e
          rw [cm_face_out u a b C2 hr]
          show (c (sk (j + 1) u)).f r = 0
          rw [sk_lt (Nat.lt_succ_of_le hsj)]
          exact z1 hu1 hu2 r hr
        | .inr ne => by
          have e : sk s (dg (Nat.pred s) u) = u := sk_dg ne
          rw [← e] at hu1 hu2 ⊢
          rw [cm_face_in s (lt_of_sk_lt s hu1) (lt_of_sk_lt s hu2) C2 hr]
    -- the cube of face s
    have P2 : CEq (sk j a) (sk j b) (cm (face n j) a b C2) (fun u => c (sk s u)) :=
      fun u hu1 hu2 r hr => match eq_or_ne' u j with
        | .inl e => by
          subst e
          rw [cm_face_out u a b C2 hr]
          show 0 = (c (sk s u)).f r
          rw [sk_ge hsj]
          exact (z2 hu1 hu2 r hr).symm
        | .inr ne => by
          have e : sk j (dg (Nat.pred j) u) = u := sk_dg ne
          rw [← e] at hu1 hu2 ⊢
          rw [cm_face_in j (lt_of_sk_lt j hu1) (lt_of_sk_lt j hu2) C2 hr]
          show (c (sk (j + 1) (sk s (dg (Nat.pred j) u)))).f r = (c (sk s (sk j (dg (Nat.pred j) u)))).f r
          rw [sk_sk hsj]
    have m1 : ((Xv h (sk s (sk j b))).obj (q : Nat)).eqv
        (((yF h hk0 hk s (Nat.le_trans hsj (Nat.le_trans hj (Nat.le_succ _))) hsk).φ (sk j a) (sk j b)
          (sk_le_sk j hab) (Nat.le_trans (sk_le_succ j b) (Nat.succ_le_succ hb))).app q (⟨fun u => c (sk s u)⟩, x))
        (((yF h hk0 hk s (Nat.le_trans hsj (Nat.le_trans hj (Nat.le_succ _))) hsk).φ (sk j a) (sk j b)
          (sk_le_sk j hab) (Nat.le_trans (sk_le_succ j b) (Nat.succ_le_succ hb))).app q
          (⟨cm (face n j) a b C2⟩, castS (E a (Nat.le_trans hab hb)) x2)) := by
      rw [ex]
      exact ((yF h hk0 hk s _ hsk).φ _ _ _ _).app_eqv q
        ⟨fun u h1 h2 r hr => (P2 u h1 h2 r hr).symm, ((Xv h (sk s (sk j a))).obj (q : Nat)).refl x⟩
    have m3 : ((Xv h (sk s (sk j b))).obj (q : Nat)).eqv
        (castS (congrArg (Xv h) (sk_sk hsj b))
          (((yF h hk0 hk (j + 1) (Nat.succ_le_succ hj) hjk).φ (sk s a) (sk s b)
            (sk_le_sk s hab) (Nat.le_trans (sk_le_succ s b) (Nat.succ_le_succ hb))).app q
            (⟨cm (face n s) a b C2⟩, x2)))
        (castS (congrArg (Xv h) (sk_sk hsj b))
          (((yF h hk0 hk (j + 1) (Nat.succ_le_succ hj) hjk).φ (sk s a) (sk s b)
            (sk_le_sk s hab) (Nat.le_trans (sk_le_succ s b) (Nat.succ_le_succ hb))).app q
            (⟨fun u => c (sk (j + 1) u)⟩, x2))) :=
      castS_eqv _ (((yF h hk0 hk (j + 1) _ hjk).φ _ _ _ _).app_eqv q
        ⟨fun u h1 h2 r hr => (P1 u h1 h2 r hr).symm, ((Xv h (sk (j + 1) (sk s a))).obj (q : Nat)).refl x2⟩)
    ((Xv h (sk s (sk j b))).obj (q : Nat)).trans m1
      (((Xv h (sk s (sk j b))).obj (q : Nat)).trans (((Xv h (sk s (sk j b))).obj (q : Nat)).symm hh) m3)

/-- two face values from faces s < s' agree -/
theorem dval_lt {s s' : Nat} (hss : s < s') (hs : s ≤ n + 2) (hsk : s ≠ k) (hs' : s' ≤ n + 2) (hsk' : s' ≠ k)
    {a b a1 b1 a2 b2 : Nat} (h1 : a1 ≤ b1) (h2 : b1 ≤ n + 1) (h1' : a2 ≤ b2) (h2' : b2 ≤ n + 1)
    (ea : sk s a1 = a) (eb : sk s b1 = b) (ea' : sk s' a2 = a) (eb' : sk s' b2 = b) {q : Nat}
    (c : Nat → DHom q 1) (hz : a < s → s < b → ∀ r, r ≤ q → (c s).f r = 0)
    (hz' : a < s' → s' < b → ∀ r, r ≤ q → (c s').f r = 0) (x : ((Xv h a).obj (q : Nat)).car) :
    ((Xv h b).obj (q : Nat)).eqv (Dval h hk0 hk s hs hsk h1 h2 ea eb c x) (Dval h hk0 hk s' hs' hsk' h1' h2' ea' eb' c x) :=
  match s', hss, hs', hsk', ea', eb', hz' with
  | 0, hss, _, _, _, _, _ => absurd hss (Nat.not_lt_zero _)
  | j + 1, hss, hs', hsk', ea', eb', hz' => by
    have hsj : s ≤ j := Nat.le_of_lt_succ hss
    have hj : j ≤ n + 1 := Nat.le_of_succ_le_succ hs'
    have na2 : a2 ≠ s := fun e => sk_ne s a1 (ea.trans (ea'.symm.trans (by rw [e]; exact sk_lt hss)))
    have nb2 : b2 ≠ s := fun e => sk_ne s b1 (eb.trans (eb'.symm.trans (by rw [e]; exact sk_lt hss)))
    have ha : sk s (dg (Nat.pred s) a2) = a2 := sk_dg na2
    have hb' : sk s (dg (Nat.pred s) b2) = b2 := sk_dg nb2
    have e1 : sk j (dg (Nat.pred s) a2) = a1 := sk_inj (i := s)
      (((sk_sk hsj _).symm.trans (by rw [ha]; exact ea')).trans ea.symm)
    have f1 : sk j (dg (Nat.pred s) b2) = b1 := sk_inj (i := s)
      (((sk_sk hsj _).symm.trans (by rw [hb']; exact eb')).trans eb.symm)
    have hab : dg (Nat.pred s) a2 ≤ dg (Nat.pred s) b2 := le_of_sk_le s (by rw [ha, hb']; exact h1')
    have hbn : dg (Nat.pred s) b2 ≤ n := match Nat.lt_or_ge (dg (Nat.pred s) b2) (n + 1) with
      | .inl hl => Nat.le_of_lt_succ hl
      | .inr hg => absurd (Nat.le_trans (Nat.le_of_eq (sk_ge (Nat.le_trans hsj hj)).symm)
          (Nat.le_trans (sk_le_sk s hg) (Nat.le_trans (Nat.le_of_eq hb') h2'))) (Nat.not_succ_le_self _)
    generalize dg (Nat.pred s) a2 = a0 at ha e1 hab
    generalize dg (Nat.pred s) b2 = b0 at hb' f1 hab hbn
    subst ha; subst hb'; subst e1; subst f1; subst ea; subst eb
    exact two_core h hk0 hk s j hsj hj hsk hsk' hab hbn c
      (fun l1 l2 => hz (Nat.lt_of_le_of_lt (Nat.le_of_eq (ea'.symm.trans
          (sk_lt (Nat.lt_trans l1 (Nat.lt_succ_of_le hsj))))) l1)
        (Nat.lt_of_lt_of_le l2 (Nat.le_trans (self_le_sk _ _) (Nat.le_of_eq eb'))))
      (fun l1 l2 => hz' (Nat.lt_of_lt_of_le (sk_lt_sk s l1) (Nat.le_of_eq (sk_ge hsj)))
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (sk_ge hsj).symm) (sk_lt_sk s l2)))
      x

/-- face values are unique -/
theorem desc_unique {a b q : Nat} {c : Nat → DHom q 1} {x : ((Xv h a).obj (q : Nat)).car}
    {y y' : ((Xv h b).obj (q : Nat)).car} (hd : Desc h hk0 hk a b q c x y) (hd' : Desc h hk0 hk a b q c x y') :
    ((Xv h b).obj (q : Nat)).eqv y y' :=
  match hd, hd' with
  | ⟨t, a1, b1, ht, htk, h1, h2, ea, eb, hz, hv⟩, ⟨t', a2, b2, ht', htk', h1', h2', ea', eb', hz', hv'⟩ =>
    have mid : ((Xv h b).obj (q : Nat)).eqv (Dval h hk0 hk t ht htk h1 h2 ea eb c x)
        (Dval h hk0 hk t' ht' htk' h1' h2' ea' eb' c x) :=
      match Nat.lt_or_ge t t' with
      | .inl hl => dval_lt h hk0 hk hl ht htk ht' htk' h1 h2 h1' h2' ea eb ea' eb' c hz hz' x
      | .inr hg => match Nat.lt_or_ge t' t with
        | .inl hl => ((Xv h b).obj (q : Nat)).symm
            (dval_lt h hk0 hk hl ht' htk' ht htk h1' h2' h1 h2 ea' eb' ea eb c hz' hz x)
        | .inr hg' => by
          have e : t = t' := Nat.le_antisymm hg' hg
          subst e
          have e2 : a1 = a2 := sk_inj (ea.trans ea'.symm)
          have f2 : b1 = b2 := sk_inj (eb.trans eb'.symm)
          subst e2; subst f2
          exact ((Xv h b).obj (q : Nat)).refl _
    ((Xv h b).obj (q : Nat)).trans hv (((Xv h b).obj (q : Nat)).trans mid (((Xv h b).obj (q : Nat)).symm hv'))

end uniq

end IC

end Found

#print axioms Found.IC.eq_or_ne'
#print axioms Found.IC.two_core
#print axioms Found.IC.dval_lt
#print axioms Found.IC.desc_unique
