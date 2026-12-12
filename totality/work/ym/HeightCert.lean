/-
  ym/HeightCert — T27, cycle 90: height certificates for the clustering distance.
  A height h on link indices with h(j) ≤ h(i) + 1 for any two links i, j of one plaquette (lipQ), h ≤ a on the links of p
  and h ≥ a + m on the links of q: every component swept from p whose support meets q has at least m plaquettes.
    hbound h s H       every link of the support s has height ≤ H
    touch_gt           touching vectors share a nonzero index
    sweep_hb           one sweep: the height bound grows by the number of added plaquettes
    iter_hb            iterates: hbound (support) (a + #C)
    height_dist        the hypothesis hdist of Cluster.cluster
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Cluster

namespace HeightCert

open YMChain GKS S2cMask S2cComp S2cIter S2cFinal AnimalRec AnimalTouch DegIdx AnimalSum CorrBound CorrInj RevInj

def hbound (h : Nat → Nat) (s : List Nat) (H : Nat) : Prop := ∀ i, gt s i ≠ 0 → h i ≤ H

def lipQ (h : Nat → Nat) (q : List Nat) : Prop := ∀ i j, gt q i ≠ 0 → gt q j ≠ 0 → h j ≤ h i + 1

def lipAll (h : Nat → Nat) : List (List Nat) → Prop
  | [] => True
  | q :: P => lipQ h q ∧ lipAll h P

theorem touch_gt : ∀ (q s : List Nat), touch q s = true → ∃ i, gt q i ≠ 0 ∧ gt s i ≠ 0
  | [], _, h => absurd h (fun c => Bool.noConfusion c)
  | _ :: _, [], h => absurd h (fun c => Bool.noConfusion c)
  | a :: q, b :: s, h => by
    rcases or_cases _ _ h with h' | h'
    · exact ⟨0, bne_ne a (and_l _ _ h'), bne_ne b (and_r _ _ h')⟩
    · obtain ⟨i, hi⟩ := touch_gt q s h'
      exact ⟨i + 1, hi⟩

theorem hb_mono (h : Nat → Nat) (s : List Nat) (H H' : Nat) (hs : hbound h s H) (hle : H ≤ H') : hbound h s H' :=
  fun i hi => Nat.le_trans (hs i hi) hle

theorem hb_add (h : Nat → Nat) (s q : List Nat) (H : Nat) (hs : hbound h s H) (hq : lipQ h q) (ht : touch q s = true) :
    hbound h (zadd s q) (H + 1) := by
  obtain ⟨i, hqi, hsi⟩ := touch_gt q s ht
  intro j hj
  rw [gt_zadd] at hj
  by_cases hsj : gt s j = 0
  · rw [hsj, Nat.zero_add] at hj
    exact Nat.le_trans (hq i j hqi hj) (Nat.succ_le_succ (hs i hsi))
  · exact Nat.le_trans (hs j hsj) (Nat.le_succ H)

theorem sweep_hb (h : Nat → Nat) : ∀ (P : List (List Nat)) (m c : List Bool) (s : List Nat) (H : Nat),
    P.length = m.length → m.length = c.length → lipAll h P →
    hbound h s (H + cnt c) → hbound h (sweep P m c s).2 (H + cnt (sweep P m c s).1)
  | [], [], [], _, _, _, _, _, hs => hs
  | q :: P, b :: m, x :: c, s, H, h1, h2, hl, hs => by
    have h1' : P.length = m.length := Nat.succ.inj h1
    have h2' : m.length = c.length := Nat.succ.inj h2
    by_cases hd : (b && !x && touch q s) = true
    · rw [sw_add q P b x m c s hd]
      have hx : x = false := by
        have := and_r _ _ (and_l _ _ hd)
        cases x with
        | false => rfl
        | true => exact absurd this (fun e => Bool.noConfusion e)
      have hs' : hbound h s (H + cnt c) := by
        have e : cnt (x :: c) = cnt c := by rw [hx]; show 0 + cnt c = cnt c; rw [Nat.zero_add]
        rw [e] at hs; exact hs
      have h3 : hbound h (zadd s q) ((H + 1) + cnt c) := by
        have := hb_add h s q (H + cnt c) hs' hl.1 (and_r _ _ hd)
        rw [show H + cnt c + 1 = (H + 1) + cnt c by lib_nat] at this; exact this
      have ih := sweep_hb h P m c (zadd s q) (H + 1) h1' h2' hl.2 h3
      show hbound h (sweep P m c (zadd s q)).2 (H + (1 + cnt (sweep P m c (zadd s q)).1))
      rw [show H + (1 + cnt (sweep P m c (zadd s q)).1) = (H + 1) + cnt (sweep P m c (zadd s q)).1 by lib_nat]
      exact ih
    · rw [sw_skip q P b x m c s hd]
      have hs' : hbound h s ((H + (if x = true then 1 else 0)) + cnt c) := by
        have e : H + cnt (x :: c) = (H + (if x = true then 1 else 0)) + cnt c := by
          show H + ((if x = true then 1 else 0) + cnt c) = _; lib_nat
        rw [e] at hs; exact hs
      have ih := sweep_hb h P m c s (H + (if x = true then 1 else 0)) h1' h2' hl.2 hs'
      show hbound h (sweep P m c s).2 (H + ((if x = true then 1 else 0) + cnt (sweep P m c s).1))
      rw [show H + ((if x = true then 1 else 0) + cnt (sweep P m c s).1) = (H + (if x = true then 1 else 0)) + cnt (sweep P m c s).1 by lib_nat]
      exact ih

theorem iter_hb (h : Nat → Nat) (P : List (List Nat)) (m : List Bool) (p : List Nat) (a : Nat) (hm : P.length = m.length)
    (hl : lipAll h P) (hp : hbound h p a) : ∀ k, hbound h (iter P m p k).2 (a + cnt (iter P m p k).1)
  | 0 => by
    show hbound h p (a + cnt (falses P.length))
    rw [AnimalLen.cnt_falses]; exact hp
  | k + 1 => sweep_hb h P m _ _ a hm (by rw [iter_len P m p hm k, hm]) hl (iter_hb h P m p a hm hl hp k)

theorem avB_false : ∀ (s q : List Nat), avB s q = false → ∃ i, gt s i ≠ 0 ∧ gt q i ≠ 0
  | _, [], h => by cases ‹List Nat› <;> exact absurd h (fun c => Bool.noConfusion c)
  | [], _ :: _, h => absurd h (fun c => Bool.noConfusion c)
  | x :: s, y :: q, h => by
    have h' : (((x == 0) || (y == 0)) && avB s q) = false := h
    cases hx : (x == 0) <;> cases hy : (y == 0) <;> rw [hx, hy] at h'
    · refine ⟨0, fun e => ?_, fun e => ?_⟩
      · have e' : x = 0 := e
        rw [e'] at hx; exact absurd hx (fun c => Bool.noConfusion c)
      · have e' : y = 0 := e
        rw [e'] at hy; exact absurd hy (fun c => Bool.noConfusion c)
    · obtain ⟨i, hi⟩ := avB_false s q h'
      exact ⟨i + 1, hi⟩
    · obtain ⟨i, hi⟩ := avB_false s q h'
      exact ⟨i + 1, hi⟩
    · obtain ⟨i, hi⟩ := avB_false s q h'
      exact ⟨i + 1, hi⟩

/-- **Height certificate ⇒ the clustering distance hypothesis.** -/
theorem height_dist (h : Nat → Nat) (P : List (List Nat)) (p q : List Nat) (a m : Nat) (hl : lipAll h P)
    (hp : hbound h p a) (hq : ∀ i, gt q i ≠ 0 → a + m ≤ h i) :
    ∀ C, memL C (filt (conn P p) (masks P.length)) → missC P p q C = false → m ≤ cnt C := by
  intro C hC hmiss
  have hm : P.length = C.length := Cs_info P p C hC
  have hb := iter_hb h P C p a hm hl hp P.length
  rw [of_decide_eq_true (mem_filt_inv _ C _ hC).2] at hb
  obtain ⟨i, hsi, hqi⟩ := avB_false _ q hmiss
  have h1 := hb i hsi
  have h2 := hq i hqi
  exact AnimalSupp.le_cancel m (cnt C) a (by rw [Nat.add_comm m a, Nat.add_comm (cnt C) a]; exact Nat.le_trans h2 h1)

end HeightCert

#print axioms HeightCert.hbound
#print axioms HeightCert.lipQ
#print axioms HeightCert.lipAll
#print axioms HeightCert.touch_gt
#print axioms HeightCert.hb_mono
#print axioms HeightCert.hb_add
#print axioms HeightCert.sweep_hb
#print axioms HeightCert.iter_hb
#print axioms HeightCert.avB_false
#print axioms HeightCert.height_dist
