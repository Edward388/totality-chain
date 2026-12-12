/-
  ym/TorusFar — T45C-g1 step 44 (periodic box geometry, part 5): the far-apart hypothesis of ym/GapHE.gap_HE for
  the plaquettes of the periodic box, with the periodic (torus) ℓ∞ distance.
    dc H k a b       b − a ≡ j − k (mod 2H) for some 0 ≤ j ≤ 2k: periodic distance of two coordinates ≤ k
    dT H k z z'      dc on all four coordinates
    dT_refl/trans/symm/mono, up_dc (one periodic step has distance ≤ 1), sh_dT
    touch_dT         two box plaquettes with a common link have base sites at distance ≤ 2
    ball_gen         (any relation D with monotonicity, triangle inequality, and D c on touching elements)
                     every element reached in k closure steps from the elements touching p0 is D (c·k)-close to p0
    far_gen          if ¬ D (c·R + c) p0 q0, no element of the R-ball around p0 touches q0
    far_T            the hypothesis hfar of gap_HE on the box: ¬ dT H (2R + 2) (base p0) (base q0)
  Lean 4 core only, no axioms.
-/
import ym.TorusDeg
import ym.ZdDist
import lib.NatLe
import lib.NatSub

namespace TorusFar

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds InjCount Degree Reach Open.YangMills Open.YangMillsC TorusIdx TorusSh TorusSites
  TorusDeg

/-! ## a generic ball estimate -/

section gen

variable {A : Type} (V : A → List Nat) (d0 : A)

def getA (Pn : List A) (i : Nat) : A := match Indep.getO Pn i with | some p => p | none => d0

theorem nthL_mapA : ∀ (Pn : List A) (i : Nat), i < Pn.length → nthL (Pn.map V) i = V (getA d0 Pn i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: Pn, i + 1, h => nthL_mapA Pn i (Nat.lt_of_succ_lt_succ h)

theorem getA_mem : ∀ (Pn : List A) (i : Nat), i < Pn.length → memL (getA d0 Pn i) Pn
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => Or.inl rfl
  | _ :: Pn, i + 1, h => Or.inr (getA_mem Pn i (Nat.lt_of_succ_lt_succ h))

theorem len_map' {B : Type} (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map' f l)

variable (D : Nat → A → A → Prop) (Good : A → Prop) (c : Nat)
  (hmono : ∀ k m a b, k ≤ m → D k a b → D m a b)
  (htr : ∀ k m a b e, D k a b → D m b e → D (k + m) a e)
  (ht : ∀ a b, Good a → Good b → touch (V a) (V b) = true → D c a b)

include d0 hmono htr ht in
/-- **balls of closure steps stay D-close** -/
theorem ball_gen (Pn : List A) (hG : ∀ a, memL a Pn → Good a) (p0 : A) (hp0 : Good p0) :
    ∀ (k i : Nat), i < Pn.length →
      nthB (iter (Vs (fun r => touch r (V p0)) (Pn.map V)) (Pn.map V).length
        (AreaUpper.tr (Pn.map V).length) k) i = true → D (c * k) (getA d0 Pn i) p0
  | 0, i, _, h => by
    have : nthB (fz (Pn.map V).length) i = false := nth_fz _ i
    exact absurd (this ▸ h) Bool.noConfusion
  | k + 1, i, hi, h => by
    let σ : List Nat → Bool := fun r => touch r (V p0)
    let P := Pn.map V
    have hiP : i < P.length := by rw [len_map']; exact hi
    rw [iter_nth σ P (AreaUpper.tr P.length) (AreaUpper.len_tr _) k i hiP] at h
    have hq : nthL P i = V (getA d0 Pn i) := nthL_mapA V d0 Pn i hi
    have gi : Good (getA d0 Pn i) := hG _ (getA_mem d0 Pn i hi)
    cases e1 : nthB (iter (Vs σ P) P.length (AreaUpper.tr P.length) k) i with
    | true => exact hmono _ _ _ _ (Nat.le_add_right (c * k) c) (ball_gen Pn hG p0 hp0 k i hi e1)
    | false =>
      rw [e1] at h
      cases e2 : σ (nthL P i) with
      | true =>
        have t : touch (V (getA d0 Pn i)) (V p0) = true := by rw [← hq]; exact e2
        exact hmono _ _ _ _ (Nat.le_add_left c (c * k)) (ht _ _ gi hp0 t)
      | false =>
        rw [e2] at h
        have h' : anyT P (iter (Vs σ P) P.length (AreaUpper.tr P.length) k) (nthL P i) = true := by
          cases ea : anyT P (iter (Vs σ P) P.length (AreaUpper.tr P.length) k) (nthL P i)
          · rw [ea] at h; cases e3 : nthB (AreaUpper.tr P.length) i <;> rw [e3] at h <;> exact absurd h (by decide)
          · rfl
        obtain ⟨j, hj, hj1, hj2⟩ := anyT_ex P _ _ h'
        have hjn : j < Pn.length := by rw [← len_map' V Pn]; exact hj
        rw [hq, nthL_mapA V d0 Pn j hjn] at hj2
        have d1 := ht _ _ gi (hG _ (getA_mem d0 Pn j hjn)) hj2
        have d2 := ball_gen Pn hG p0 hp0 k j hjn hj1
        have := htr _ _ _ _ _ d1 d2
        rw [Nat.add_comm] at this
        exact this

include d0 hmono htr ht in
/-- **far elements are not reached** -/
theorem far_gen (hsym : ∀ k a b, D k a b → D k b a) (Pn : List A) (hG : ∀ a, memL a Pn → Good a)
    (p0 q0 : A) (hp0 : Good p0) (hq0 : Good q0) (R : Nat) (hfar : ¬ D (c * R + c) p0 q0) :
    ∀ i, i < (Pn.map V).length →
      nthB (ball (fun r => touch r (V p0)) (Pn.map V) R) i = true →
      touch (nthL (Pn.map V) i) (V q0) = false := by
  intro i hi hb
  have hin : i < Pn.length := by rw [← len_map' V Pn]; exact hi
  cases e : touch (nthL (Pn.map V) i) (V q0) with
  | false => rfl
  | true =>
    rw [nthL_mapA V d0 Pn i hin] at e
    have d1 := ht _ _ (hG _ (getA_mem d0 Pn i hin)) hq0 e
    have d2 := ball_gen V d0 D Good c hmono htr ht Pn hG p0 hp0 R i hin hb
    exact absurd (htr _ _ _ _ _ (hsym _ _ _ d2) d1) hfar

end gen

/-! ## the periodic distance -/

/-- periodic distance of two coordinates at most k -/
def dc (H k : Nat) (a b : Int) : Prop :=
  ∃ (j : Nat) (m : Int), j ≤ k + k ∧ b + Int.ofNat k = a + Int.ofNat j + Int.ofNat (2 * H) * m

theorem dc_refl (H : Nat) (a : Int) : dc H 0 a a := ⟨0, 0, Nat.le_refl 0, by show a + 0 = a + 0 + Int.ofNat (2 * H) * 0; lib_int⟩

theorem dc_trans (H k1 k2 : Nat) (a b e : Int) (h1 : dc H k1 a b) (h2 : dc H k2 b e) : dc H (k1 + k2) a e := by
  obtain ⟨j1, m1, hj1, e1⟩ := h1
  obtain ⟨j2, m2, hj2, e2⟩ := h2
  refine ⟨j1 + j2, m1 + m2, ?_, ?_⟩
  · have t := Nat.add_le_add hj1 hj2
    rw [Nat.add_add_add_comm] at t; exact t
  · show e + (Int.ofNat k1 + Int.ofNat k2) = a + (Int.ofNat j1 + Int.ofNat j2) + Int.ofNat (2 * H) * (m1 + m2)
    calc e + (Int.ofNat k1 + Int.ofNat k2) = (e + Int.ofNat k2) + Int.ofNat k1 := by lib_int
      _ = (b + Int.ofNat j2 + Int.ofNat (2 * H) * m2) + Int.ofNat k1 := by rw [e2]
      _ = (b + Int.ofNat k1) + Int.ofNat j2 + Int.ofNat (2 * H) * m2 := by lib_int
      _ = (a + Int.ofNat j1 + Int.ofNat (2 * H) * m1) + Int.ofNat j2 + Int.ofNat (2 * H) * m2 := by rw [e1]
      _ = a + (Int.ofNat j1 + Int.ofNat j2) + Int.ofNat (2 * H) * (m1 + m2) := by lib_int

theorem dc_symm (H k : Nat) (a b : Int) (h : dc H k a b) : dc H k b a := by
  obtain ⟨j, m, hj, e⟩ := h
  refine ⟨k + k - j, -m, Nat.le_trans (Nat.le_add_right _ j) (Nat.le_of_eq (LibNatSub.sub_add hj)), ?_⟩
  have es : Int.ofNat (k + k - j) + Int.ofNat j = Int.ofNat k + Int.ofNat k :=
    congrArg Int.ofNat (LibNatSub.sub_add hj)
  calc a + Int.ofNat k = (a + Int.ofNat j + Int.ofNat (2 * H) * m) + Int.ofNat k + (- Int.ofNat j)
          + (- (Int.ofNat (2 * H) * m)) := by lib_int
    _ = (b + Int.ofNat k) + Int.ofNat k + (- Int.ofNat j) + (- (Int.ofNat (2 * H) * m)) := by rw [e]
    _ = b + (Int.ofNat k + Int.ofNat k) + (- Int.ofNat j) + Int.ofNat (2 * H) * (- m) := by lib_int
    _ = b + (Int.ofNat (k + k - j) + Int.ofNat j) + (- Int.ofNat j) + Int.ofNat (2 * H) * (- m) := by rw [es]
    _ = b + Int.ofNat (k + k - j) + Int.ofNat (2 * H) * (- m) := by lib_int

theorem dc_mono (H k k' : Nat) (a b : Int) (hk : k ≤ k') (h : dc H k a b) : dc H k' a b := by
  obtain ⟨j, m, hj, e⟩ := h
  have ht : k + (k' - k) = k' := LibNatSub.add_sub_of_le hk
  generalize k' - k = t at ht
  rw [← ht]
  refine ⟨j + t, m, Nat.le_trans (Nat.add_le_add_right hj t) (by lib_nat_le), ?_⟩
  show b + (Int.ofNat k + Int.ofNat t) = a + (Int.ofNat j + Int.ofNat t) + Int.ofNat (2 * H) * m
  calc b + (Int.ofNat k + Int.ofNat t) = (b + Int.ofNat k) + Int.ofNat t := by lib_int
    _ = (a + Int.ofNat j + Int.ofNat (2 * H) * m) + Int.ofNat t := by rw [e]
    _ = a + (Int.ofNat j + Int.ofNat t) + Int.ofNat (2 * H) * m := by lib_int

/-- one periodic step moves a coordinate by at most 1 -/
theorem up_dc (H : Nat) (a : Int) : dc H 1 a (up H a) := by
  unfold up
  by_cases h : a + 1 = Int.ofNat H
  · rw [if_pos h]
    refine ⟨2, -1, Nat.le_refl 2, ?_⟩
    have ha : a = Int.ofNat H + (-1) :=
      calc a = (a + 1) + (-1) := by lib_int
        _ = Int.ofNat H + (-1) := by rw [h]
    rw [two_H, ha]
    show - Int.ofNat H + 1 = Int.ofNat H + (-1) + 2 + (Int.ofNat H + Int.ofNat H) * (-1)
    lib_int
  · rw [if_neg h]
    refine ⟨2, 0, Nat.le_refl 2, ?_⟩
    show a + 1 + 1 = a + 2 + Int.ofNat (2 * H) * 0
    lib_int

/-- periodic ℓ∞ distance of two sites at most k -/
def dT (H k : Nat) (z z' : Site) : Prop := dc H k z.c0 z'.c0 ∧ dc H k z.c1 z'.c1 ∧ dc H k z.c2 z'.c2 ∧ dc H k z.c3 z'.c3

theorem dT_refl (H : Nat) (z : Site) : dT H 0 z z := ⟨dc_refl H _, dc_refl H _, dc_refl H _, dc_refl H _⟩

theorem dT_trans (H k1 k2 : Nat) (z w v : Site) (h1 : dT H k1 z w) (h2 : dT H k2 w v) : dT H (k1 + k2) z v :=
  ⟨dc_trans H k1 k2 _ _ _ h1.1 h2.1, dc_trans H k1 k2 _ _ _ h1.2.1 h2.2.1, dc_trans H k1 k2 _ _ _ h1.2.2.1 h2.2.2.1,
    dc_trans H k1 k2 _ _ _ h1.2.2.2 h2.2.2.2⟩

theorem dT_symm (H k : Nat) (z w : Site) (h : dT H k z w) : dT H k w z :=
  ⟨dc_symm H k _ _ h.1, dc_symm H k _ _ h.2.1, dc_symm H k _ _ h.2.2.1, dc_symm H k _ _ h.2.2.2⟩

theorem dT_mono (H k k' : Nat) (z w : Site) (hk : k ≤ k') (h : dT H k z w) : dT H k' z w :=
  ⟨dc_mono H k k' _ _ hk h.1, dc_mono H k k' _ _ hk h.2.1, dc_mono H k k' _ _ hk h.2.2.1, dc_mono H k k' _ _ hk h.2.2.2⟩

theorem dc01 (H : Nat) (a : Int) : dc H 1 a a := dc_mono H 0 1 a a (Nat.zero_le 1) (dc_refl H a)

theorem sh_dT (H : Nat) (z : Site) : ∀ μ : Dir, dT H 1 z (z.sh H μ)
  | .d0 => ⟨up_dc H _, dc01 H _, dc01 H _, dc01 H _⟩
  | .d1 => ⟨dc01 H _, up_dc H _, dc01 H _, dc01 H _⟩
  | .d2 => ⟨dc01 H _, dc01 H _, up_dc H _, dc01 H _⟩
  | .d3 => ⟨dc01 H _, dc01 H _, dc01 H _, up_dc H _⟩

theorem dT01 (H : Nat) (z : Site) : dT H 1 z z := ⟨dc01 H _, dc01 H _, dc01 H _, dc01 H _⟩

/-! ## touching plaquettes are close -/

/-- the link in slot s of a plaquette sits at a site of distance ≤ 1 from the base site -/
theorem slot_site (H : Nat) (z : Site) (pl : Dir × Dir) (hz : InBoxB H z) :
    ∀ s, memL s [0, 1, 2, 3] → ∃ w ρ, comp s (quadOf H (z, pl)) = linkIdx H w ρ ∧ dT H 1 z w ∧ InBoxB H w := by
  intro s hs
  rcases hs with hs | hs | hs | hs | hs
  · rw [hs]; exact ⟨z, pl.1, rfl, dT01 H z, hz⟩
  · rw [hs]; exact ⟨z.sh H pl.1, pl.2, rfl, sh_dT H z pl.1, sh_in H z hz pl.1⟩
  · rw [hs]; exact ⟨z.sh H pl.2, pl.1, rfl, sh_dT H z pl.2, sh_in H z hz pl.2⟩
  · rw [hs]; exact ⟨z, pl.2, rfl, dT01 H z, hz⟩
  · exact False.elim hs

/-- **touching box plaquettes have base sites at periodic distance ≤ 2** -/
theorem touch_dT (H L : Nat) (p p' : Site × (Dir × Dir)) (hp : InBoxB H p.1) (hp' : InBoxB H p'.1)
    (h : touch (vecT L (quadOf H p)) (vecT L (quadOf H p')) = true) : dT H 2 p.1 p'.1 := by
  obtain ⟨l, h1, h2⟩ := ZdDist.touch_ex _ _ h
  have s1 := slot_spec l _ (nzb_nth_vecT L _ l h1)
  have s2 := slot_spec l _ (nzb_nth_vecT L _ l h2)
  obtain ⟨z, pl⟩ := p
  obtain ⟨z', pl'⟩ := p'
  obtain ⟨w, ρ, ew, dw, bw⟩ := slot_site H z pl hp _ s1.2
  obtain ⟨w', ρ', ew', dw', bw'⟩ := slot_site H z' pl' hp' _ s2.2
  have e : linkIdx H w ρ = linkIdx H w' ρ' := by rw [← ew, ← ew', s1.1, s2.1]
  have ww := (linkIdx_injB H w w' ρ ρ' bw bw' e).1
  rw [← ww] at dw'
  exact dT_trans H 1 1 z w z' dw (dT_symm H 1 z' w dw')

/-! ## the far-apart hypothesis on the box -/

/-- **the hypothesis hfar of gap_HE on the periodic box** -/
theorem far_T (H L : Nat) (p0 q0 : Site × (Dir × Dir)) (hp0 : InBoxB H p0.1) (hq0 : InBoxB H q0.1) (R : Nat)
    (hfar : ¬ dT H (2 * R + 2) p0.1 q0.1) :
    ∀ i, i < ((PL H).map (fun p => vecT L (quadOf H p))).length →
      nthB (ball (fun r => touch r (vecT L (quadOf H p0))) ((PL H).map (fun p => vecT L (quadOf H p))) R) i = true →
      touch (nthL ((PL H).map (fun p => vecT L (quadOf H p))) i) (vecT L (quadOf H q0)) = false :=
  far_gen (fun p => vecT L (quadOf H p)) p0 (fun k a b => dT H k a.1 b.1) (fun a => InBoxB H a.1) 2
    (fun k m a b hkm h => dT_mono H k m a.1 b.1 hkm h)
    (fun k m a b e h1 h2 => dT_trans H k m a.1 b.1 e.1 h1 h2)
    (fun a b ha hb h => touch_dT H L a b ha hb h)
    (fun k a b h => dT_symm H k a.1 b.1 h)
    (PL H) (fun a ha => mem_sites H a.1 (mem_PL H a ha).1) p0 q0 hp0 hq0 R hfar

end TorusFar

#print axioms TorusFar.ball_gen
#print axioms TorusFar.far_gen
#print axioms TorusFar.dc_trans
#print axioms TorusFar.dc_symm
#print axioms TorusFar.dc_mono
#print axioms TorusFar.up_dc
#print axioms TorusFar.touch_dT
#print axioms TorusFar.far_T
