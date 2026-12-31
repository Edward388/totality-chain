/-
  T153 ((infinity,1)-categories), part 39. found/IC39 — cubes for the
  homotopy coherent nerve.  The mapping space C[Delta^n](i, j) is the nerve of
  the poset of subsets of {i..j} containing i and j, a cube (Delta^1)^(i,j)
  with one coordinate for each t, i < t < j (coordinate 1 = t is in the
  subset).  A q-simplex of the cube is a family of maps [q] -> [1] indexed by
  the global vertex names t; only i < t < j are compared.  A map
  g : [m] -> [n] acts by images of subsets:
    (g_* c)_u = max { c_s : i < s < j, g s = u }   (0 if there is no s),
  and this action is functorial (cm_id, cm_comp) and respects equality
  (cm_resp, cm_eqv).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC38

namespace Found

namespace IC

open Simp

universe w

/-! ## finite maxima -/

/-- bor h m = max (h 0, ..., h (m-1)), 0 for m = 0 -/
def bor (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => mx2 (bor h m) (h m)

theorem bor_le1 {h : Nat → Nat} (hb : ∀ s, h s ≤ 1) : ∀ m, bor h m ≤ 1
  | 0 => Nat.zero_le 1
  | m + 1 => mx2_le (bor_le1 hb m) (hb m)

theorem bor_mono {h h' : Nat → Nat} (hh : ∀ s, h s ≤ h' s) : ∀ m, bor h m ≤ bor h' m
  | 0 => Nat.le_refl 0
  | m + 1 => mx2_mono (bor_mono hh m) (hh m)

theorem bor_congr {h h' : Nat → Nat} : ∀ m, (∀ s, s < m → h s = h' s) → bor h m = bor h' m
  | 0, _ => rfl
  | m + 1, hh => by
    show mx2 (bor h m) (h m) = mx2 (bor h' m) (h' m)
    rw [bor_congr m (fun s hs => hh s (Nat.lt_succ_of_lt hs)), hh m (Nat.lt_succ_self m)]

theorem le_bor {h : Nat → Nat} : ∀ m s, s < m → h s ≤ bor h m
  | 0, _, hs => absurd hs (Nat.not_lt_zero _)
  | m + 1, s, hs => match Nat.lt_or_ge s m with
    | .inl hl => Nat.le_trans (le_bor m s hl) (le_mx2_l _ _)
    | .inr hg => by
      have e : s = m := Nat.le_antisymm (Nat.le_of_lt_succ hs) hg
      rw [e]; exact le_mx2_r _ _

theorem bor_one {h : Nat → Nat} : ∀ m, bor h m = 1 → ∃ s, s < m ∧ h s = 1
  | 0, e => absurd e (fun e => Nat.noConfusion e)
  | m + 1, e => match mx2_cases (bor h m) (h m) with
    | .inl e' => match bor_one m (e'.symm.trans e) with
      | ⟨s, hs, hv⟩ => ⟨s, Nat.lt_succ_of_lt hs, hv⟩
    | .inr e' => ⟨m, Nat.lt_succ_self m, e'.symm.trans e⟩

theorem one_bor {h : Nat → Nat} (hb : ∀ s, h s ≤ 1) {m s : Nat} (hs : s < m) (hv : h s = 1) : bor h m = 1 :=
  Nat.le_antisymm (bor_le1 hb m) (Nat.le_trans (Nat.le_of_eq hv.symm) (le_bor m s hs))

/-- two values in {0, 1} that are 1 together are equal -/
theorem eq01 {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (h1 : a = 1 → b = 1) (h2 : b = 1 → a = 1) : a = b :=
  match a, b, ha, hb with
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => absurd (h2 rfl) (fun e => Nat.noConfusion e)
  | 1, 0, _, _ => absurd (h1 rfl) (fun e => Nat.noConfusion e)
  | 1, 1, _, _ => rfl
  | a + 2, _, ha, _ => absurd ha (fun h => Nat.not_succ_le_zero a (Nat.le_of_succ_le_succ h))
  | 0, b + 2, _, hb => absurd hb (fun h => Nat.not_succ_le_zero b (Nat.le_of_succ_le_succ h))
  | 1, b + 2, _, hb => absurd hb (fun h => Nat.not_succ_le_zero b (Nat.le_of_succ_le_succ h))

/-! ## selection of the summands -/

/-- v if i < s and x = t, else 0 -/
def selC (i t s x v : Nat) : Nat := cond (gtb s i) (cond (gtb x t) 0 (cond (gtb t x) 0 v)) 0

theorem selC_in {i t s x v : Nat} (hs : i < s) (hx : x = t) : selC i t s x v = v := by
  show cond (gtb s i) (cond (gtb x t) 0 (cond (gtb t x) 0 v)) 0 = v
  rw [lt_gtb s i hs, hx, le_gtb t t (Nat.le_refl t)]
  rfl

theorem selC_le (i t s x v : Nat) : selC i t s x v ≤ v := by
  show cond (gtb s i) (cond (gtb x t) 0 (cond (gtb t x) 0 v)) 0 ≤ v
  exact match gtb s i, gtb x t, gtb t x with
  | true, true, _ => Nat.zero_le v
  | true, false, true => Nat.zero_le v
  | true, false, false => Nat.le_refl v
  | false, _, _ => Nat.zero_le v

theorem selC_mono (i t s x : Nat) {v v' : Nat} (h : v ≤ v') : selC i t s x v ≤ selC i t s x v' := by
  show cond (gtb s i) (cond (gtb x t) 0 (cond (gtb t x) 0 v)) 0 ≤
    cond (gtb s i) (cond (gtb x t) 0 (cond (gtb t x) 0 v')) 0
  exact match gtb s i, gtb x t, gtb t x with
  | true, true, _ => Nat.le_refl 0
  | true, false, true => Nat.le_refl 0
  | true, false, false => h
  | false, _, _ => Nat.le_refl 0

theorem selC_one {i t s x v : Nat} (h : selC i t s x v = 1) : i < s ∧ x = t ∧ v = 1 := by
  revert h
  show cond (gtb s i) (cond (gtb x t) 0 (cond (gtb t x) 0 v)) 0 = 1 → i < s ∧ x = t ∧ v = 1
  exact match hsi : gtb s i, hxt : gtb x t, htx : gtb t x with
  | true, true, _ => fun e => absurd e (fun e => Nat.noConfusion e)
  | true, false, true => fun e => absurd e (fun e => Nat.noConfusion e)
  | true, false, false => fun e => ⟨gtb_t s i hsi, Nat.le_antisymm (gtb_f x t hxt) (gtb_f t x htx), e⟩
  | false, _, _ => fun e => absurd e (fun e => Nat.noConfusion e)

/-! ## the action on cubes -/

section cube

variable {m n q : Nat}

/-- the summand family at coordinate t and time r -/
def cmH (g : DHom m n) (i t : Nat) (c : Nat → DHom q 1) (r : Nat) (s : Nat) : Nat := selC i t s (g.f s) ((c s).f r)

theorem cmH_le1 (g : DHom m n) (i t : Nat) (c : Nat → DHom q 1) {r : Nat} (hr : r ≤ q) (s : Nat) :
    cmH g i t c r s ≤ 1 :=
  Nat.le_trans (selC_le _ _ _ _ _) ((c s).bound r hr)

/-- the cube map g_* on (i, j) -/
def cm (g : DHom m n) (i j : Nat) (c : Nat → DHom q 1) (t : Nat) : DHom q 1 :=
  ⟨fun r => bor (cmH g i t c r) j,
    fun r hr => bor_mono (fun s => selC_mono _ _ _ _ ((c s).mono r hr)) j,
    fun _ hr => bor_le1 (cmH_le1 g i t c hr) j⟩

theorem cm_one {g : DHom m n} {i j t : Nat} {c : Nat → DHom q 1} {r : Nat} (h : (cm g i j c t).f r = 1) :
    ∃ s, i < s ∧ s < j ∧ g.f s = t ∧ (c s).f r = 1 :=
  match bor_one j h with
  | ⟨s, hs, hv⟩ => match selC_one hv with
    | ⟨h1, h2, h3⟩ => ⟨s, h1, hs, h2, h3⟩

theorem one_cm {g : DHom m n} {i j t : Nat} {c : Nat → DHom q 1} {r : Nat} (hr : r ≤ q) {s : Nat}
    (h1 : i < s) (h2 : s < j) (h3 : g.f s = t) (h4 : (c s).f r = 1) : (cm g i j c t).f r = 1 :=
  one_bor (cmH_le1 g i t c hr) h2 ((selC_in h1 h3).trans h4)

theorem cm_le1 (g : DHom m n) (i j t : Nat) (c : Nat → DHom q 1) {r : Nat} (hr : r ≤ q) : (cm g i j c t).f r ≤ 1 :=
  (cm g i j c t).bound r hr

/-- cubes agree on the open interval (a, b) -/
def CEq (a b : Nat) (c c' : Nat → DHom q 1) : Prop := ∀ t, a < t → t < b → ∀ r, r ≤ q → (c t).f r = (c' t).f r

theorem cm_id {i j : Nat} (c : Nat → DHom q 1) : CEq i j (cm (dId n) i j c) c :=
  fun t hit htj r hr => eq01 (cm_le1 _ _ _ _ _ hr) ((c t).bound r hr)
    (fun h => match cm_one h with
      | ⟨s, _, _, e, hv⟩ => by
        have e' : s = t := e
        rw [← e']; exact hv)
    (fun h => one_cm hr hit htj rfl h)

/-- the action on cubes respects composition: (g ∘ h)_* = g_* ∘ h_* -/
theorem cm_comp {k : Nat} (h : DHom k m) (g : DHom m n) {i j : Nat} (hj : j ≤ k)
    (c : Nat → DHom q 1) :
    CEq (g.f (h.f i)) (g.f (h.f j)) (cm (dComp h g) i j c) (cm g (h.f i) (h.f j) (cm h i j c)) :=
  fun t ht1 ht2 r hr => eq01 (cm_le1 _ _ _ _ _ hr) (cm_le1 _ _ _ _ _ hr)
    (fun e => match cm_one e with
      | ⟨s, his, hsj, hgs, hv⟩ =>
        have hsk : s ≤ k := Nat.le_trans (Nat.le_of_lt hsj) hj
        have hle1 : h.f i ≤ h.f s := dmono h (Nat.le_of_lt his) hsk
        have hle2 : h.f s ≤ h.f j := dmono h (Nat.le_of_lt hsj) hj
        have hgs' : g.f (h.f s) = t := hgs
        have hn1 : h.f i ≠ h.f s := fun e' =>
          Nat.lt_irrefl t (Nat.lt_of_le_of_lt (Nat.le_of_eq ((congrArg g.f e').trans hgs').symm) ht1)
        have hn2 : h.f s ≠ h.f j := fun e' =>
          Nat.lt_irrefl t (Nat.lt_of_lt_of_le ht2 (Nat.le_of_eq ((congrArg g.f e').symm.trans hgs')))
        one_cm hr (Nat.lt_of_le_of_ne hle1 hn1) (Nat.lt_of_le_of_ne hle2 hn2) hgs (one_cm hr his hsj rfl hv))
    (fun e => match cm_one e with
      | ⟨u, _, _, hgu, hv⟩ => match cm_one hv with
        | ⟨s, his, hsj, hsu, hv'⟩ => one_cm hr his hsj (by
            show g.f (h.f s) = t
            rw [hsu]; exact hgu) hv')

/-- pointwise equal maps act equally -/
theorem cm_resp {g g' : DHom m n} (e : ∀ s, s ≤ m → g.f s = g'.f s) {i j : Nat} (hj : j ≤ m)
    (c : Nat → DHom q 1) (t : Nat) : ∀ r, (cm g i j c t).f r = (cm g' i j c t).f r :=
  fun r => bor_congr j (fun s hs => by
    show selC i t s (g.f s) ((c s).f r) = selC i t s (g'.f s) ((c s).f r)
    rw [e s (Nat.le_trans (Nat.le_of_lt hs) hj)])

/-- cubes equal on (i, j) have equal images -/
theorem cm_eqv (g : DHom m n) {i j : Nat} {c c' : Nat → DHom q 1} (e : CEq i j c c') (t : Nat) :
    ∀ r, r ≤ q → (cm g i j c t).f r = (cm g i j c' t).f r :=
  fun r hr => bor_congr j (fun s hs => match Nat.lt_or_ge i s with
    | .inl his => by
      show selC i t s (g.f s) ((c s).f r) = selC i t s (g.f s) ((c' s).f r)
      rw [e s his hs r hr]
    | .inr hsi => by
      show selC i t s (g.f s) ((c s).f r) = selC i t s (g.f s) ((c' s).f r)
      have e1 : gtb s i = false := le_gtb s i hsi
      show cond (gtb s i) (cond (gtb (g.f s) t) 0 (cond (gtb t (g.f s)) 0 ((c s).f r))) 0 =
        cond (gtb s i) (cond (gtb (g.f s) t) 0 (cond (gtb t (g.f s)) 0 ((c' s).f r))) 0
      rw [e1]; rfl)

/-- a coordinate that is 1 maps to a coordinate that is 1 -/
theorem cm_at {g : DHom m n} {i j t : Nat} {c : Nat → DHom q 1} (hit : i < t) (htj : t < j)
    {r : Nat} (hr : r ≤ q) (h : (c t).f r = 1) : (cm g i j c (g.f t)).f r = 1 :=
  one_cm hr hit htj rfl h

/-- restricting the interval: on (g t, g j) the images over (i, j) and over (t, j) agree -/
theorem cm_right {g : DHom m n} {i t j : Nat} (hit : i < t) (htj : t < j) (hj : j ≤ m) (c : Nat → DHom q 1) :
    CEq (g.f t) (g.f j) (cm g i j c) (cm g t j c) :=
  fun u hu1 _ r hr => eq01 (cm_le1 _ _ _ _ _ hr) (cm_le1 _ _ _ _ _ hr)
    (fun e => match cm_one e with
      | ⟨s, _, hsj, hgs, hv⟩ =>
        have hts : t < s := match Nat.lt_or_ge t s with
          | .inl h => h
          | .inr h => absurd (Nat.lt_of_lt_of_le hu1 (by
              rw [← hgs]; exact dmono g h (Nat.le_trans (Nat.le_of_lt htj) hj))) (Nat.lt_irrefl _)
        one_cm hr hts hsj hgs hv)
    (fun e => match cm_one e with
      | ⟨s, hts, hsj, hgs, hv⟩ => one_cm hr (Nat.lt_trans hit hts) hsj hgs hv)

/-- restricting the interval: on (g i, g t) the images over (i, j) and over (i, t) agree -/
theorem cm_left {g : DHom m n} {i t j : Nat} (htj : t < j) (hj : j ≤ m) (c : Nat → DHom q 1) :
    CEq (g.f i) (g.f t) (cm g i j c) (cm g i t c) :=
  fun u _ hu2 r hr => eq01 (cm_le1 _ _ _ _ _ hr) (cm_le1 _ _ _ _ _ hr)
    (fun e => match cm_one e with
      | ⟨s, his, hsj, hgs, hv⟩ =>
        have hst : s < t := match Nat.lt_or_ge s t with
          | .inl h => h
          | .inr h => absurd (Nat.lt_of_lt_of_le hu2 (by
              rw [← hgs]; exact dmono g h (Nat.le_trans (Nat.le_of_lt hsj) hj))) (Nat.lt_irrefl _)
        one_cm hr his hst hgs hv)
    (fun e => match cm_one e with
      | ⟨s, his, hst, hgs, hv⟩ => one_cm hr his (Nat.lt_trans hst htj) hgs hv)

end cube

/-! ## the cube as a simplicial set -/

/-- the cube (Delta^1)^(a, b) -/
def CubeS (a b : Nat) : SSet.{w} where
  obj := fun (q : Nat) => ⟨ULift.{w} (Nat → DHom q 1), fun c c' => CEq a b c.down c'.down,
    fun _ _ _ _ _ _ => rfl, fun h t h1 h2 r hr => (h t h1 h2 r hr).symm,
    fun h k t h1 h2 r hr => (h t h1 h2 r hr).trans (k t h1 h2 r hr)⟩
  map g c := ⟨fun t => dComp g (c.down t)⟩
  map_eqv {_ _} g {_ _} h := fun t h1 h2 r hr => h t h1 h2 _ (g.bound r hr)
  map_resp {_ _ _ _} c e := fun t _ _ r hr => congrArg (c.down t).f (e r hr)
  map_id _ _ := fun _ _ _ _ _ => rfl
  map_comp _ _ _ := fun _ _ _ _ _ => rfl

end IC

end Found

#print axioms Found.IC.bor_one
#print axioms Found.IC.one_bor
#print axioms Found.IC.eq01
#print axioms Found.IC.selC_one
#print axioms Found.IC.cm_id
#print axioms Found.IC.cm_comp
#print axioms Found.IC.cm_resp
#print axioms Found.IC.cm_eqv
#print axioms Found.IC.cm_right
#print axioms Found.IC.cm_left
#print axioms Found.IC.CubeS
#print axioms Found.IC.bor_le1
#print axioms Found.IC.bor_mono
#print axioms Found.IC.bor_congr
#print axioms Found.IC.le_bor
#print axioms Found.IC.selC_in
#print axioms Found.IC.selC_le
#print axioms Found.IC.selC_mono
#print axioms Found.IC.cmH_le1
#print axioms Found.IC.cm_one
#print axioms Found.IC.one_cm
#print axioms Found.IC.cm_le1
#print axioms Found.IC.cm_at
