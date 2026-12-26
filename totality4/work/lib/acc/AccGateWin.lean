/-
  lib/acc/AccGateWin.lean — T46 shared library, P vs NP cell 5' (round 759). **Pairs won by one gate of a circuit
  computing the second count bit.** In a MOD_2-of-MOD_6 circuit with pairwise different gate sets, assign each pair of
  inputs to the heaviest non-affine gate containing both (Pe, Wt, AccAssign). Then every gate g0 of size s wins at
  most sum over G of floor(6 Y(g0, G) / (|G| + 1)) + 16 s pairs (gate_win): small or affine gates trivially; for
  s >= 17 the window and chunk partners either give a heavier gate covering all but t <= 3 inputs (case (i), at most
  6 s pairs) or q = s / 3 distinct partners of size <= s (case (ii), averaging + floor division).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCharge
namespace LibAccGateWin
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccSubXor (sub cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd cntS_eqOn)
open LibAccMod3Gates (sz)
open LibAccDegCancel (allB allB_mem)
open LibAccDegPartner (partner)
open LibAccSelSum (sub_eq len_le_sz)
open LibAccChunk (rm rm_mem rm_nd rm_len rm_cover)
open LibAccOneFacet (exB exB_t exB_f)
open LibAccTopPartners (fnd fnd_spec exB_of allB_of)
open LibAccSubPeriod (Fm affine window)
open LibAccAffPair (elems elems_lt elems_nd elems_in elems_all elems_len)
open LibAccB2Wires43 (nonaff_of le3_of)
open LibAccPeel (cnt_split0 add_le_cancel)
open LibAccGateMerge (andT)
open LibAccAssign (win)
open LibAccAsgBound (aG aG_sq aG_big)
open LibAccAsgAvg (asg_avg)
open LibAccFloor (le_dv dv_sum_le dv_mono_den dv_mul_le)
open LibAccCharge (Y inj_le)

/-- Eligibility: g is non-affine and contains both inputs (below n). -/
def Pe (n : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat) : Nat → Nat → Nat → Bool :=
  fun x y g => (!affine (fm g) && (S g x && Nat.blt x n)) && (S g y && Nat.blt y n)

def Wt (n : Nat) (S : Nat → Nat → Bool) : Nat → Nat := fun g => sz (S g) n

theorem sz_false : ∀ n, sz (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by
    show sz (fun _ => false) n + cond (false && true) 1 0 = 0
    rw [sz_false n]; rfl

theorem diff_sz (P : Nat → Bool) (L : List Nat) (n : Nat) (hnd : nd L = true)
    (hm : ∀ j, memB L j = true → j < n) (hin : allB L P = true) :
    sz (fun j => P j && !memB L j) n + L.length ≤ sz P n := by
  have e := cnt_split0 P (memB L) (fun _ => true) n (fun j _ h => allB_mem P L hin j h)
  have l := len_le_sz (memB L) n L hnd hm (allB_of (memB L) L (fun j h => h))
  show cntS (fun j => P j && !memB L j) (fun _ => true) n + L.length ≤ cntS P (fun _ => true) n
  rw [e]
  exact Nat.add_le_add_left l _

theorem blt_of {j n : Nat} (h : j < n) : Nat.blt j n = true := Nat.ble_eq_true_of_le h

theorem sz_cut (P : Nat → Bool) (n : Nat) : sz (fun j => P j && Nat.blt j n) n = sz P n :=
  cntS_eqOn _ _ _ n (fun j hj => by rw [blt_of hj, Bool.and_true])

theorem sz_cut2 (P Q : Nat → Bool) (n : Nat) :
    sz (fun j => (P j && Nat.blt j n) && Q j) n = sz (fun j => P j && Q j) n :=
  cntS_eqOn _ _ _ n (fun j hj => by rw [blt_of hj, Bool.and_true])

theorem ind_mono (a b : Bool) (h : a = true → b = true) : ind a ≤ ind b := by
  cases a
  · cases b <;> decide
  · rw [h rfl]; exact Nat.le_refl _

theorem blt_f {s x : Nat} (h : Nat.blt s x = false) : x ≤ s := by
  cases Nat.lt_or_ge s x with
  | inl l => rw [show Nat.blt s x = true from Nat.ble_eq_true_of_le l] at h; exact Bool.noConfusion h
  | inr g => exact g

/-- **Pairs won by one gate.** -/
theorem gate_win (n r : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => Fm (fm g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hfm : ∀ g, g < r → fm g < 64)
    (hdist : ∀ g g', g < r → g' < r → g ≠ g' → ∃ j, j < n ∧ S g j ≠ S g' j)
    (g0 : Nat) (hg0 : g0 < r) :
    aG n r (Pe n S fm) (Wt n S) g0
      ≤ gsum (fun G => LibMod.dv (sz (S G) n + 1) (6 * Y n r (Pe n S fm) (Wt n S) g0 (S G))) r
        + 16 * sz (S g0) n := by
  let S' : Nat → Bool := fun j => S g0 j && Nat.blt j n
  have hP : ∀ x y, Pe n S fm x y g0 = true → S' x = true ∧ S' y = true := by
    intro x y h
    have a := andT _ _ h
    exact ⟨(andT _ _ a.1).2, a.2⟩
  have sS' : sz S' n = sz (S g0) n := sz_cut (S g0) n
  cases ha : affine (fm g0)
  case true =>
    have b := aG_sq n r (Pe n S fm) (Wt n S) g0 (fun _ => false) (fun x y h => by
      have e : Pe n S fm x y g0 = false := by
        show ((!affine (fm g0) && (S g0 x && Nat.blt x n)) && (S g0 y && Nat.blt y n)) = false
        rw [ha]; rfl
      rw [e] at h; exact Bool.noConfusion h)
    rw [sz_false] at b
    exact Nat.le_trans b (Nat.zero_le _)
  case false =>
  generalize hs : sz (S g0) n = s at sS' ⊢
  cases Nat.lt_or_ge s 17 with
  | inl small =>
    have b := aG_sq n r (Pe n S fm) (Wt n S) g0 S' hP
    rw [sS'] at b
    exact Nat.le_trans b (Nat.le_trans (Nat.mul_le_mul_right s (Nat.le_of_lt_succ small)) (Nat.le_add_left _ _))
  | inr big =>
  obtain ⟨d, hd1, hd2, hco⟩ := window (fm g0) (hfm g0 hg0) ha s (Nat.le_trans (by decide) big)
  have d3 : 3 ≤ d := by
    have a : 17 ≤ d + 3 := Nat.le_trans big hd1
    exact Nat.le_trans (by decide : 3 ≤ 14) (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ a)))
  obtain ⟨k, hk⟩ := Nat.le.dest d3
  have dk : d = k + 3 := by rw [← hk, Nat.add_comm]
  obtain ⟨t, ht⟩ := Nat.le.dest hd2
  rw [dk] at hco ht hd1
  have t3 : t ≤ 3 := le3_of (k + 3) t (by rw [ht]; exact hd1)
  let E := elems (S g0) n
  have Elen : E.length = k + 3 + t := by rw [elems_len, hs, ← ht]
  obtain ⟨q, hqd⟩ : ∃ q, q = LibMod.dv 3 s := ⟨_, rfl⟩
  have hq3 : q * 3 ≤ s := by rw [hqd, Nat.mul_comm]; exact dv_mul_le 3 s
  have hs3 : s + 1 ≤ q * 3 + 3 := by
    have sp := LibMod.spec 3 s
    have ml := LibMod.md_lt (by decide : 0 < 3) s
    rw [← hqd] at sp
    generalize LibMod.md 3 s = m at sp ml
    have e1 : s + 1 = q * 3 + (m + 1) := by rw [sp]; generalize q = q0; lib_nat
    rw [e1]; exact Nat.add_le_add_left ml _
  have hqt : q * t ≤ k + 3 + t := Nat.le_trans (Nat.mul_le_mul_left q t3) (by rw [ht]; exact hq3)
  let L : Nat → List Nat := fun i => rm E (i * t) t
  have Lnd : ∀ i, nd (L i) = true := fun i => rm_nd E (i * t) t (elems_nd _ n)
  have Lm : ∀ i j, memB (L i) j = true → j < n := fun i j h => elems_lt _ n j (rm_mem j E (i * t) t h)
  have Llen : ∀ i, i < q → (L i).length = k + 3 := by
    intro i hi
    have pre : i * t + t ≤ E.length := by
      rw [Elen, ← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right t hi) hqt
    have e := rm_len E (i * t) t pre
    rw [Elen] at e
    exact LibInt.nadd_right_cancel t e
  have Lin : ∀ i, allB (L i) (S g0) = true := fun i =>
    allB_of (S g0) (L i) (fun j hj => elems_in _ n j (rm_mem j E (i * t) t hj))
  let p : Nat → Nat → Bool := fun i g => (!Nat.beq g g0) && allB (L i) (S g) && sub (k + 3) (Fm (fm g))
  have ex : ∀ i, i < q → exB (p i) r = true := by
    intro i hi
    obtain ⟨g, hg, hne, hin, hc⟩ := partner n r k S (fun g => Fm (fm g)) hC (L i) (Lnd i) (Lm i) (Llen i hi) g0 hg0 (Lin i) hco
    refine exB_of (p i) r g hg ?_
    show ((!Nat.beq g g0) && allB (L i) (S g) && sub (k + 3) (Fm (fm g))) = true
    rw [LibAccMod2Affine.beq_ne hne, hin, hc]; rfl
  let G : Nat → Nat := fun i => fnd (p i) r
  have Gs : ∀ i, i < q → G i < r ∧ p i (G i) = true := fun i hi => fnd_spec (p i) r (ex i hi)
  have pparts : ∀ i, i < q → G i ≠ g0 ∧ allB (L i) (S (G i)) = true ∧ sub (k + 3) (Fm (fm (G i))) = true := by
    intro i hi
    have h := (Gs i hi).2
    have h' : ((!Nat.beq (G i) g0) && allB (L i) (S (G i)) && sub (k + 3) (Fm (fm (G i)))) = true := h
    cases a : Nat.beq (G i) g0
    · cases b : allB (L i) (S (G i))
      · rw [a, b] at h'; exact Bool.noConfusion h'
      · cases c : sub (k + 3) (Fm (fm (G i)))
        · rw [a, b, c] at h'; exact Bool.noConfusion h'
        · exact ⟨fun e => by rw [e, LibMod.beq_self] at a; exact Bool.noConfusion a, rfl, rfl⟩
    · rw [a] at h'; exact Bool.noConfusion h'
  have hPG : ∀ i, i < q → ∀ x y, memB (L i) x = true → memB (L i) y = true → Pe n S fm x y (G i) = true := by
    intro i hi x y hx hy
    have P := pparts i hi
    have na : affine (fm (G i)) = false := nonaff_of (fm (G i)) (k + 1) P.2.2
    show ((!affine (fm (G i)) && (S (G i) x && Nat.blt x n)) && (S (G i) y && Nat.blt y n)) = true
    rw [na, allB_mem _ _ P.2.1 x hx, allB_mem _ _ P.2.1 y hy, blt_of (Lm i x hx), blt_of (Lm i y hy)]; rfl
  have szL : ∀ i, i < q → sz (fun j => S g0 j && !memB (L i) j) n ≤ t := by
    intro i hi
    have dz := diff_sz (S g0) (L i) n (Lnd i) (Lm i) (Lin i)
    rw [Llen i hi, hs, ← ht, Nat.add_comm (k + 3) t] at dz
    exact add_le_cancel _ t (k + 3) dz
  cases hb : exB (fun i => Nat.blt s (sz (S (G i)) n)) q
  case true =>
    obtain ⟨i, hi, hlt⟩ := exB_t _ q hb
    have hw : Wt n S g0 < Wt n S (G i) := by
      show sz (S g0) n < sz (S (G i)) n
      rw [hs]; exact Nat.le_of_ble_eq_true hlt
    have b := aG_big n r (Pe n S fm) (Wt n S) g0 S' hP (L i) (G i) (Gs i hi).1 (hPG i hi) hw
    rw [sz_cut2 (S g0) (fun j => !memB (L i) j) n, sS'] at b
    refine Nat.le_trans b (Nat.le_trans ?_ (Nat.le_add_left _ _))
    have u := Nat.mul_le_mul_right s (Nat.le_trans (szL i hi) t3)
    have e : 16 * s = 2 * (3 * s) + 10 * s := by generalize s = s0; lib_nat
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 u) (Nat.le_add_right _ _)
  case false =>
  have allsmall : ∀ i, i < q → sz (S (G i)) n ≤ s := fun i hi => blt_f (exB_f _ q hb i hi)
  have dif : ∀ i j, i < j → j < q → G i ≠ G j := by
    intro i j hij hj e
    have hi : i < q := Nat.lt_trans hij hj
    have Pi := pparts i hi
    have Pj := pparts j hj
    have cov : ∀ y, y < n → S g0 y = true → S (G i) y = true := by
      intro y hy hy2
      have c := rm_cover y E (i * t) t (j * t) t (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right t hij)
        (elems_all _ n y hy hy2)
      cases a : memB (rm E (i * t) t) y
      · rw [a, Bool.false_or] at c
        have Pj2 := Pj.2.1
        rw [← e] at Pj2
        exact allB_mem (S (G i)) (L j) Pj2 y c
      · exact allB_mem (S (G i)) (L i) Pi.2.1 y a
    have szle : sz (S (G i)) n ≤ sz (S g0) n := by rw [hs]; exact allsmall i hi
    have eq := sub_eq (S g0) (S (G i)) n cov szle
    obtain ⟨jj, hjj, hne⟩ := hdist (G i) g0 (Gs i hi).1 hg0 Pi.1
    exact hne (eq jj hjj).symm
  have inj : ∀ i j, i < q → j < q → G i = G j → i = j := by
    intro i j hi hj e
    cases Nat.lt_or_ge i j with
    | inl l => exact absurd e (dif i j l hj)
    | inr g =>
      cases Nat.lt_or_ge j i with
      | inl l2 => exact absurd e.symm (dif j i l2 hi)
      | inr g2 => exact Nat.le_antisymm g2 g
  have q5 : 5 ≤ q := by
    cases Nat.lt_or_ge q 5 with
    | inr g => exact g
    | inl l =>
      exfalso
      have a : q * 3 + 3 ≤ 4 * 3 + 3 := Nat.add_le_add_right (Nat.mul_le_mul_right 3 (Nat.le_of_lt_succ l)) 3
      have b : 17 + 1 ≤ 4 * 3 + 3 := Nat.le_trans (Nat.add_le_add_right big 1) (Nat.le_trans hs3 a)
      exact absurd b (by decide)
  obtain ⟨q', hq'⟩ := Nat.le.dest (Nat.le_trans (by decide : 2 ≤ 5) q5)
  have qq : q = q' + 2 := by rw [← hq', Nat.add_comm]
  have q'3 : 3 ≤ q' := by
    have a : 3 + 2 ≤ q' + 2 := by rw [← qq]; exact q5
    exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ a)
  have hD : s + 1 ≤ 6 * q' := by
    have a : s + 1 ≤ 3 * q' + 9 := by
      have e : q * 3 + 3 = 3 * q' + 9 := by rw [qq]; generalize q' = x; lib_nat
      rw [← e]; exact hs3
    have b : 3 * q' + 9 ≤ 3 * q' + 3 * q' := Nat.add_le_add_left (Nat.mul_le_mul_left 3 q'3) _
    have e2 : 3 * q' + 3 * q' = 6 * q' := by generalize q' = x; lib_nat
    exact Nat.le_trans a (Nat.le_trans b (Nat.le_of_eq e2))
  have Dpos : 0 < 6 * q' := Nat.lt_of_lt_of_le (Nat.succ_pos s) hD
  have hone : ∀ x, S' x = true → ∀ i j, i < q → j < q → i ≠ j → (memB (L i) x || memB (L j) x) = true := by
    intro x hx i j hi hj hne
    have a := andT _ _ hx
    have xn : x < n := Nat.le_of_ble_eq_true a.2
    have mE := elems_all _ n x xn a.1
    cases Nat.lt_or_ge i j with
    | inl l => exact rm_cover x E (i * t) t (j * t) t (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right t l) mE
    | inr g =>
      have l : j < i := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
      have c := rm_cover x E (j * t) t (i * t) t (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right t l) mE
      rw [Bool.or_comm]; exact c
  have avg := asg_avg n r q (Pe n S fm) (Wt n S) g0 S' L hP hone
  let Yi : Nat → Nat := fun i => Y n r (Pe n S fm) (Wt n S) g0 (S (G i))
  have XY : ∀ i, i < q → gsum (fun x => gsum (fun y =>
      ind ((!Nat.beq x y && win (Pe n S fm x y) (Wt n S) r g0) && (memB (L i) x && memB (L i) y))) n) n ≤ Yi i := by
    intro i hi
    have P := pparts i hi
    exact gsum_le _ _ n (fun x _ => gsum_le _ _ n (fun y _ => ind_mono _ _ (fun h => by
      have a := andT _ _ h
      have b := andT _ _ a.2
      rw [a.1, allB_mem _ _ P.2.1 x b.1, allB_mem _ _ P.2.1 y b.2]; rfl)))
  have avg2 := Nat.le_trans avg (Nat.add_le_add_right (gsum_le _ _ q XY) _)
  generalize aG n r (Pe n S fm) (Wt n S) g0 = A at avg2 ⊢
  have avg3 : (q' + 2) * A ≤ gsum Yi q + 2 * A := by rw [← qq]; exact avg2
  have e1 : (q' + 2) * A = q' * A + 2 * A := by generalize q' = x; lib_nat
  rw [e1] at avg3
  have hX : q' * A ≤ gsum Yi q := add_le_cancel _ _ (2 * A) avg3
  have h6 : (6 * q') * A ≤ gsum (fun i => 6 * Yi i) q := by
    rw [gsum_mul]
    have e : (6 * q') * A = 6 * (q' * A) := by generalize q' = x; lib_nat
    rw [e]; exact Nat.mul_le_mul_left 6 hX
  have hdv := le_dv (6 * q') _ A Dpos h6
  have hsum := dv_sum_le (6 * q') Dpos (fun i => 6 * Yi i) q
  let f : Nat → Nat := fun H => LibMod.dv (sz (S H) n + 1) (6 * Y n r (Pe n S fm) (Wt n S) g0 (S H))
  have hmono : gsum (fun i => LibMod.dv (6 * q') (6 * Yi i)) q ≤ gsum (fun i => f (G i)) q :=
    gsum_le _ _ q (fun i hi => dv_mono_den (sz (S (G i)) n + 1) (6 * q') _ (Nat.succ_pos _)
      (Nat.le_trans (Nat.succ_le_succ (allsmall i hi)) hD))
  have hinj : gsum (fun i => f (G i)) q ≤ gsum f r := inj_le r G q f (fun i hi => (Gs i hi).1) inj
  have hq16 : q ≤ 16 * s := by
    have a : q ≤ q * 3 := by
      have e : q * 3 = q + 2 * q := by generalize q = x; lib_nat
      rw [e]; exact Nat.le_add_right _ _
    exact Nat.le_trans (Nat.le_trans a hq3) (by
      have e : 16 * s = s + 15 * s := by generalize s = x; lib_nat
      rw [e]; exact Nat.le_add_right _ _)
  exact Nat.le_trans hdv (Nat.le_trans hsum (Nat.add_le_add (Nat.le_trans hmono hinj) hq16))

end LibAccGateWin

#print axioms LibAccGateWin.Pe
#print axioms LibAccGateWin.Wt
#print axioms LibAccGateWin.sz_false
#print axioms LibAccGateWin.diff_sz
#print axioms LibAccGateWin.blt_of
#print axioms LibAccGateWin.sz_cut
#print axioms LibAccGateWin.sz_cut2
#print axioms LibAccGateWin.ind_mono
#print axioms LibAccGateWin.blt_f
#print axioms LibAccGateWin.gate_win
