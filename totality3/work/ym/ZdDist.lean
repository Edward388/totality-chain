/-
  ym/ZdDist — T45, cycle 80 (Lad4 step 4): closure steps versus lattice distance on Z^d.

  dcl k x y : every coordinate of x and y differs by at most k (ℓ∞ distance ≤ k).
    dcl_trans, dcl_mono        triangle inequality, monotonicity
    shared_dcl                 two plaquettes with a common link have base points at distance ≤ 1
    touch_shared               touching link vectors share a link of LL
    ball_dist                  every plaquette reached in k closure steps from the plaquettes touching p0 has its base
                               within distance k of p0's base
    far_ok                     if dist(base p0, base q0) > R + 1, no plaquette of the R-ball around p0 touches q0 —
                               the hypothesis hfar of GapG.gap_G / GapH.gap_H
  So on Z^d the strong-coupling clustering decays like u^R with R = dist(p, q) − 2.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.ZdDegree

namespace ZdDist

open YMChain Closure Factor Seeds InjCount ZdLinks ZdDegree Degree Reach

def dcl (k : Nat) (x y : List Nat) : Prop := ∀ i, nthN x i ≤ nthN y i + k ∧ nthN y i ≤ nthN x i + k

theorem dcl_symm (k : Nat) (x y : List Nat) (h : dcl k x y) : dcl k y x := fun i => ⟨(h i).2, (h i).1⟩

theorem dcl_trans (k m : Nat) (x y z : List Nat) (h1 : dcl k x y) (h2 : dcl m y z) : dcl (k + m) x z := fun i =>
  ⟨Nat.le_trans (h1 i).1 (by
      have := Nat.add_le_add_right (h2 i).1 k
      rw [Nat.add_assoc, Nat.add_comm m k] at this; exact this),
   Nat.le_trans (h2 i).2 (by
      have := Nat.add_le_add_right (h1 i).2 m
      rw [Nat.add_assoc] at this; exact this)⟩

theorem dcl_mono (k m : Nat) (x y : List Nat) (hkm : k ≤ m) (h : dcl k x y) : dcl m x y := fun i =>
  ⟨Nat.le_trans (h i).1 (Nat.add_le_add_left hkm _), Nat.le_trans (h i).2 (Nat.add_le_add_left hkm _)⟩

theorem shf_coord : ∀ (y : List Nat) (ν i : Nat), nthN y i ≤ nthN (shf y ν) i ∧ nthN (shf y ν) i ≤ nthN y i + 1
  | [], _, _ => ⟨Nat.le_refl _, Nat.le_succ _⟩
  | a :: y, 0, 0 => ⟨Nat.le_succ a, Nat.le_refl _⟩
  | a :: y, 0, _ + 1 => ⟨Nat.le_refl _, Nat.le_succ _⟩
  | a :: y, _ + 1, 0 => ⟨Nat.le_refl a, Nat.le_succ a⟩
  | a :: y, ν + 1, i + 1 => shf_coord y ν i

/-- the point of a link of p lies in [y, y + 1] coordinatewise -/
theorem link_point (x : List Nat) (μ : Nat) (p : Pq) (h : linkIn (x, μ) p = true) :
    ∀ i, nthN p.1 i ≤ nthN x i ∧ nthN x i ≤ nthN p.1 i + 1 := by
  obtain ⟨y, a, b⟩ := p
  rcases linkIn_cases x μ y a b h with ⟨_, ex⟩ | ⟨_, ex⟩ <;> intro i <;> rcases ex with e | e <;> rw [e]
  · exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  · exact shf_coord y b i
  · exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  · exact shf_coord y a i

theorem shared_dcl (l : Lk) (p q : Pq) (hp : linkIn l p = true) (hq : linkIn l q = true) : dcl 1 p.1 q.1 := by
  obtain ⟨x, μ⟩ := l
  intro i
  have a := link_point x μ p hp i
  have b := link_point x μ q hq i
  exact ⟨Nat.le_trans a.1 b.2, Nat.le_trans b.1 a.2⟩

theorem touch_ex : ∀ (u v : List Nat), touch u v = true → ∃ i, nzb (nthN u i) = true ∧ nzb (nthN v i) = true
  | [], _, h => absurd h Bool.noConfusion
  | _ :: _, [], h => absurd h Bool.noConfusion
  | a :: u, b :: v, h => by
    have h' : ((nzb a && nzb b) || touch u v) = true := h
    cases e : (nzb a && nzb b) with
    | true =>
      cases ea : nzb a <;> cases eb : nzb b <;> rw [ea, eb] at e
      · exact absurd e Bool.noConfusion
      · exact absurd e Bool.noConfusion
      · exact absurd e Bool.noConfusion
      · exact ⟨0, ea, eb⟩
    | false =>
      rw [e, Bool.false_or] at h'
      obtain ⟨i, h1, h2⟩ := touch_ex u v h'
      exact ⟨i + 1, h1, h2⟩

theorem touch_shared (LL : List Lk) (p q : Pq) (h : touch (vec LL p) (vec LL q) = true) :
    ∃ l, linkIn l p = true ∧ linkIn l q = true := by
  obtain ⟨i, h1, h2⟩ := touch_ex _ _ h
  rw [nthN_vec] at h1 h2
  cases e : Indep.getO LL i with
  | none => rw [e] at h1; exact absurd h1 Bool.noConfusion
  | some l => rw [e] at h1 h2; exact ⟨l, h1, h2⟩

theorem touch_dcl (LL : List Lk) (p q : Pq) (h : touch (vec LL p) (vec LL q) = true) : dcl 1 p.1 q.1 := by
  obtain ⟨l, h1, h2⟩ := touch_shared LL p q h
  exact shared_dcl l p q h1 h2

def getP (Pn : List Pq) (i : Nat) : Pq := match Indep.getO Pn i with | some p => p | none => ([], 0, 0)

theorem nthL_map (LL : List Lk) : ∀ (Pn : List Pq) (i : Nat), i < Pn.length → nthL (Pn.map (vec LL)) i = vec LL (getP Pn i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: Pn, i + 1, h => nthL_map LL Pn i (Nat.lt_of_succ_lt_succ h)

/-- **Balls of closure steps stay within lattice distance.** -/
theorem ball_dist (LL : List Lk) (Pn : List Pq) (p0 : Pq) :
    ∀ (k i : Nat), i < Pn.length →
      nthB (iter (Vs (fun r => touch r (vec LL p0)) (Pn.map (vec LL))) (Pn.map (vec LL)).length
        (AreaUpper.tr (Pn.map (vec LL)).length) k) i = true → dcl k (getP Pn i).1 p0.1
  | 0, i, _, h => by
    have : nthB (fz (Pn.map (vec LL)).length) i = false := nth_fz _ i
    exact absurd (this ▸ h) Bool.noConfusion
  | k + 1, i, hi, h => by
    let σ : List Nat → Bool := fun r => touch r (vec LL p0)
    let P := Pn.map (vec LL)
    have hiP : i < P.length := by rw [StripAxial.len_map_g]; exact hi
    rw [iter_nth σ P (AreaUpper.tr P.length) (AreaUpper.len_tr _) k i hiP] at h
    have hq : nthL P i = vec LL (getP Pn i) := nthL_map LL Pn i hi
    cases e1 : nthB (iter (Vs σ P) P.length (AreaUpper.tr P.length) k) i with
    | true => exact dcl_mono k (k + 1) _ _ (Nat.le_succ k) (ball_dist LL Pn p0 k i hi e1)
    | false =>
      rw [e1] at h
      cases e2 : σ (nthL P i) with
      | true =>
        have t : touch (vec LL (getP Pn i)) (vec LL p0) = true := by rw [← hq]; exact e2
        exact dcl_mono 1 (k + 1) _ _ (Nat.succ_le_succ (Nat.zero_le k)) (touch_dcl LL _ _ t)
      | false =>
        rw [e2] at h
        have h' : anyT P (iter (Vs σ P) P.length (AreaUpper.tr P.length) k) (nthL P i) = true := by
          cases ea : anyT P (iter (Vs σ P) P.length (AreaUpper.tr P.length) k) (nthL P i)
          · rw [ea] at h; cases e3 : nthB (AreaUpper.tr P.length) i <;> rw [e3] at h <;> exact absurd h (by decide)
          · rfl
        obtain ⟨j, hj, hj1, hj2⟩ := anyT_ex P _ _ h'
        have hjn : j < Pn.length := by rw [← StripAxial.len_map_g (vec LL) Pn]; exact hj
        rw [hq, nthL_map LL Pn j hjn] at hj2
        have d1 := touch_dcl LL _ _ hj2
        have d2 := ball_dist LL Pn p0 k j hjn hj1
        have := dcl_trans 1 k _ _ _ d1 d2
        rw [Nat.add_comm] at this
        exact this

/-- **Far plaquettes are not reached.** -/
theorem far_ok (LL : List Lk) (Pn : List Pq) (p0 q0 : Pq) (R : Nat) (hfar : ¬ dcl (R + 1) p0.1 q0.1) :
    ∀ i, i < (Pn.map (vec LL)).length →
      nthB (ball (fun r => touch r (vec LL p0)) (Pn.map (vec LL)) R) i = true →
      touch (nthL (Pn.map (vec LL)) i) (vec LL q0) = false := by
  intro i hi hb
  have hin : i < Pn.length := by rw [← StripAxial.len_map_g (vec LL) Pn]; exact hi
  cases e : touch (nthL (Pn.map (vec LL)) i) (vec LL q0) with
  | false => rfl
  | true =>
    rw [nthL_map LL Pn i hin] at e
    have d1 := touch_dcl LL _ _ e
    have d2 := ball_dist LL Pn p0 R i hin hb
    exact absurd (dcl_trans R 1 _ _ _ (dcl_symm R _ _ d2) d1) hfar

end ZdDist

#print axioms ZdDist.dcl_trans
#print axioms ZdDist.shared_dcl
#print axioms ZdDist.touch_dcl
#print axioms ZdDist.ball_dist
#print axioms ZdDist.far_ok
