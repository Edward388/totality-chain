/-
  lib/acc/AccDep3Fail.lean — T46 shared library, P vs NP cell 5' (round 1039, wall W60d3or: one hash member fails).
  The combinatorial step of CGPT Lemma 16 (original read, cgpt.txt 696-800) at depth 3 for OR_n. Bottom gates are
  split by degree (dg: inputs read with nonzero weight mod 6): Big (> Dhi), Band (in (Dlo, Dhi]), Sm (<= Dlo). Ein
  are the inputs of band gates; the merged depth-2 list Ng has the small bottom gates and, for each middle gate, the
  inputs it reaches through small bottom gates. For any input set X, separating with S1 = Big ∪ {bad small} and
  S2 = {bad merged middle gates} on P = X minus Ein (AccSep3DX) gives
  |X| + 1 <= 10 (bad merged gates + |Big| + 2) + |X ∩ Ein| (dep3_fail), the hypothesis of AccScaleSumRm.all_failR.
    orR, dg, Big, Sm, Band, Ein, Ng (definitions);
    orR_intro, bad_two, ns_of, and_t, gsum_split, cX_split, cnt_or, pj, sm_of, big_f, dep3_fail
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSep3DX
import lib.acc.AccScaleSumRm
import lib.acc.AccDep2Wire
namespace LibAccDep3Fail
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccDep2Sub (emb)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up outT)
open LibAccHashSum (fact gsum_add)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX inX gsum_le)
open LibAccScaleSum (bad Sc)
open LibAccDep2Wire (Ns cntS_eq cnt_two ble_false)

def orR (g : Nat → Bool) : Nat → Bool
  | 0 => false
  | R + 1 => orR g R || g R

theorem orR_intro (g : Nat → Bool) : ∀ R t, t < R → g t = true → orR g R = true
  | 0, t, h, _ => absurd h (Nat.not_lt_zero t)
  | R + 1, t, h, hg => by
    show (orR g R || g R) = true
    match Nat.lt_or_ge t R with
    | .inl l => rw [orR_intro g R t l hg]; rfl
    | .inr ge =>
      have e : t = R := Nat.le_antisymm (Nat.le_of_lt_succ h) ge
      rw [← e, hg]; cases orR g t <;> rfl

/-- degree of a bottom gate, and the three classes. -/
def dg (n : Nat) (ab : Nat → Nat → Nat) (t : Nat) : Nat := cX (Ns ab t) n
def Big (n Dhi : Nat) (ab : Nat → Nat → Nat) (t : Nat) : Bool := Nat.blt Dhi (dg n ab t)
def Sm (n Dlo : Nat) (ab : Nat → Nat → Nat) (t : Nat) : Bool := Nat.ble (dg n ab t) Dlo
def Band (n Dlo Dhi : Nat) (ab : Nat → Nat → Nat) (t : Nat) : Bool := !(Big n Dhi ab t) && !(Sm n Dlo ab t)

/-- inputs of band gates. -/
def Ein (n R Dlo Dhi : Nat) (ab : Nat → Nat → Nat) (j : Nat) : Bool := orR (fun t => Band n Dlo Dhi ab t && Ns ab t j) R

/-- the merged depth-2 gate list: small bottom gates, then middle gates through small bottom gates. -/
def Ng (n R Dlo : Nat) (ab w : Nat → Nat → Nat) (k j : Nat) : Bool :=
  cond (Nat.blt k R) (Sm n Dlo ab k && Ns ab k j) (orR (fun t => Sm n Dlo ab t && Ns w (k - R) t && Ns ab t j) R)

theorem bad_two (N X : Nat → Bool) (n j j' : Nat) (hb : bad N X n = false) (hj : j < n) (hj' : j' < n)
    (a : (N j && X j) = true) (b : (N j' && X j') = true) : j = j' := by
  have lt2 := ble_false _ hb
  match Nat.lt_or_ge j j' with
  | .inl l => exact absurd (cnt_two (fun i => N i && X i) n j j' l hj' a b) (Nat.not_le_of_gt lt2)
  | .inr g =>
    match Nat.lt_or_ge j' j with
    | .inl l => exact absurd (cnt_two (fun i => N i && X i) n j' j l hj b a) (Nat.not_le_of_gt lt2)
    | .inr g' => exact Nat.le_antisymm g' g

theorem ns_of (ab : Nat → Nat → Nat) (t j : Nat) (h : Nat.beq (md 6 (ab t j)) 0 = false) : Ns ab t j = true := by
  show (!(Nat.beq (md 6 (ab t j)) 0)) = true
  rw [h]; rfl

theorem and_t (a b : Bool) (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl

theorem gsum_split (f : Nat → Nat) (R : Nat) : ∀ r, gsum f (R + r) = gsum f R + gsum (fun i => f (R + i)) r
  | 0 => rfl
  | r + 1 => by
    show gsum f (R + r) + f (R + r) = gsum f R + (gsum (fun i => f (R + i)) r + f (R + r))
    rw [gsum_split f R r, Nat.add_assoc]

theorem cX_split (X E : Nat → Bool) : ∀ n, cX X n = cX (fun j => X j && !(E j)) n + cX (fun j => E j && X j) n
  | 0 => rfl
  | n + 1 => by
    show cX X n + ind (X n) = (cX (fun j => X j && !(E j)) n + ind (X n && !(E n))) + (cX (fun j => E j && X j) n + ind (E n && X n))
    rw [cX_split X E n]
    generalize cX (fun j => X j && !(E j)) n = A
    generalize cX (fun j => E j && X j) n = B
    cases X n <;> cases E n
    · show A + B + 0 = A + 0 + (B + 0); rfl
    · show A + B + 0 = A + 0 + (B + 0); rfl
    · show A + B + 1 = A + 1 + (B + 0); lib_nat
    · show A + B + 1 = A + 0 + (B + 1); lib_nat

theorem cnt_or (A B : Nat → Bool) : ∀ R, cntS (fun t => A t || B t) R ≤ cntS A R + cntS B R
  | 0 => Nat.le_refl 0
  | R + 1 => by
    show cntS (fun t => A t || B t) R + cond (A R || B R) 1 0 ≤ (cntS A R + cond (A R) 1 0) + (cntS B R + cond (B R) 1 0)
    have ih := cnt_or A B R
    have e : (cntS A R + cond (A R) 1 0) + (cntS B R + cond (B R) 1 0) = (cntS A R + cntS B R) + (cond (A R) 1 0 + cond (B R) 1 0) := by lib_nat
    rw [e]
    refine Nat.add_le_add ih ?_
    cases A R <;> cases B R <;> decide

theorem pj (X E : Nat → Bool) (j : Nat) (h : (X j && !(E j)) = true) : X j = true ∧ E j = false := by
  cases hx : X j <;> cases he : E j <;> rw [hx, he] at h <;> first | exact absurd h (by decide) | exact ⟨rfl, rfl⟩

theorem sm_of (n R Dlo Dhi : Nat) (ab : Nat → Nat → Nat) (t j : Nat) (ht : t < R) (hbig : Big n Dhi ab t = false)
    (hns : Ns ab t j = true) (hE : Ein n R Dlo Dhi ab j = false) : Sm n Dlo ab t = true := by
  cases hs : Sm n Dlo ab t with
  | true => rfl
  | false =>
    have hb : (Band n Dlo Dhi ab t && Ns ab t j) = true := by
      show ((!(Big n Dhi ab t) && !(Sm n Dlo ab t)) && Ns ab t j) = true
      rw [hbig, hs, hns]; rfl
    have := orR_intro (fun t => Band n Dlo Dhi ab t && Ns ab t j) R t ht hb
    have h2 : Ein n R Dlo Dhi ab j = true := this
    rw [hE] at h2
    exact absurd h2 (by decide)

theorem big_f (n Dhi : Nat) (ab : Nat → Nat → Nat) (t : Nat) (b : Bool) (h : (Big n Dhi ab t || b) = false) :
    Big n Dhi ab t = false ∧ b = false := by
  cases e1 : Big n Dhi ab t <;> cases e2 : b <;> rw [e1, e2] at h <;> first | exact absurd h (by decide) | exact ⟨rfl, rfl⟩

/-- **One hash member fails: the depth-3 counting inequality.** A depth-3 MOD_6 circuit computing OR_n: for every
    input set X, |X| + 1 <= 10 (bad merged gates + |Big| + 2) + |X ∩ E|, where Big are the bottom gates of degree
    > Dhi, E the inputs of bottom gates of degree in (Dlo, Dhi], and the merged list has the small bottom gates
    (degree <= Dlo) and the middle gates connected to the inputs through small bottom gates. -/
theorem dep3_fail (n R r Dlo Dhi : Nat) (ab hb w h : Nat → Nat → Nat) (T : Nat → Bool) (X : Nat → Bool)
    (hc : ∀ x, outT T r [(R, w, h)] (fun t => bv n ab hb t x) = LibAccDavCover.anyT x n) :
    cX X n + 1 ≤ 10 * (gsum (fun k => ind (bad (Ng n R Dlo ab w k) X n)) (R + r) + cntS (Big n Dhi ab) R + 2) +
      cX (fun j => Ein n R Dlo Dhi ab j && X j) n := by
  let P : Nat → Bool := fun j => X j && !(Ein n R Dlo Dhi ab j)
  let S1 : Nat → Bool := fun t => Big n Dhi ab t || bad (Ng n R Dlo ab w t) X n
  let S2 : Nat → Bool := fun i => bad (Ng n R Dlo ab w (R + i)) X n
  have hs1 : ∀ t, t < R → S1 t = false → ∀ j j', j < n → j' < n → P j = true → P j' = true →
      Nat.beq (md 6 (ab t j)) 0 = false → Nat.beq (md 6 (ab t j')) 0 = false → j = j' := by
    intro t ht e j j' hj hj' pj1 pj2 a b
    have bb := big_f n Dhi ab t _ e
    have q1 := pj X (Ein n R Dlo Dhi ab) j pj1
    have q2 := pj X (Ein n R Dlo Dhi ab) j' pj2
    have s1 := sm_of n R Dlo Dhi ab t j ht bb.1 (ns_of ab t j a) q1.2
    have g1 : Ng n R Dlo ab w t j = true := by
      show cond (Nat.blt t R) (Sm n Dlo ab t && Ns ab t j) _ = true
      rw [LibAccSignQ.blt_lt ht, s1, ns_of ab t j a]; rfl
    have g2 : Ng n R Dlo ab w t j' = true := by
      show cond (Nat.blt t R) (Sm n Dlo ab t && Ns ab t j') _ = true
      rw [LibAccSignQ.blt_lt ht, s1, ns_of ab t j' b]; rfl
    exact bad_two _ X n j j' bb.2 hj hj' (and_t _ _ g1 q1.1) (and_t _ _ g2 q2.1)
  have hs2 : ∀ i, i < r → S2 i = false → ∀ t t', t < R → t' < R → S1 t = false → S1 t' = false →
      Nat.beq (md 6 (w i t)) 0 = false → Nat.beq (md 6 (w i t')) 0 = false →
      ∀ j j', j < n → j' < n → P j = true → P j' = true →
      Nat.beq (md 6 (ab t j)) 0 = false → Nat.beq (md 6 (ab t' j')) 0 = false → j = j' := by
    intro i hi e t t' ht ht' e1 e1' wn wn' j j' hj hj' pj1 pj2 a b
    have q1 := pj X (Ein n R Dlo Dhi ab) j pj1
    have q2 := pj X (Ein n R Dlo Dhi ab) j' pj2
    have s1 := sm_of n R Dlo Dhi ab t j ht (big_f n Dhi ab t _ e1).1 (ns_of ab t j a) q1.2
    have s2 := sm_of n R Dlo Dhi ab t' j' ht' (big_f n Dhi ab t' _ e1').1 (ns_of ab t' j' b) q2.2
    have g : ∀ u k, u < R → Sm n Dlo ab u = true → Ns w i u = true → Ns ab u k = true →
        Ng n R Dlo ab w (R + i) k = true := by
      intro u k hu su wu au
      show cond (Nat.blt (R + i) R) _ (orR (fun t => Sm n Dlo ab t && Ns w (R + i - R) t && Ns ab t k) R) = true
      rw [LibAccSignQ.blt_ge R i, LibAccSep3.add_sub_l]
      exact orR_intro _ R u hu (by rw [su, wu, au]; rfl)
    exact bad_two _ X n j j' e hj hj'
      (and_t _ _ (g t j ht s1 (ns_of w i t wn) (ns_of ab t j a)) q1.1)
      (and_t _ _ (g t' j' ht' s2 (ns_of w i t' wn') (ns_of ab t' j' b)) q2.1)
  match Nat.lt_or_ge (cntS P n) (10 * (cntS S1 R + cntS S2 r + 1) + 1) with
  | .inr g =>
    exact absurd (LibAccSep3DX.sep3DX n R r ab hb w h T S1 S2 P (fun x => LibAccDavCover.anyT x n) hs1 hs2 g
      (fun y hy => LibAccSep3DX.or_sepX P n y hy) hc) (fun q => q)
  | .inl l =>
    have c1 : cntS S1 R ≤ cntS (Big n Dhi ab) R + cntS (fun t => bad (Ng n R Dlo ab w t) X n) R :=
      cnt_or _ _ R
    have gs : gsum (fun k => ind (bad (Ng n R Dlo ab w k) X n)) (R + r) =
        cntS (fun t => bad (Ng n R Dlo ab w t) X n) R + cntS S2 r := by
      rw [gsum_split, cntS_eq, cntS_eq]
    have sp : cX X n = cntS P n + cX (fun j => Ein n R Dlo Dhi ab j && X j) n := by
      rw [cX_split X (Ein n R Dlo Dhi ab) n, cntS_eq]; rfl
    rw [gs, sp]
    generalize cX (fun j => Ein n R Dlo Dhi ab j && X j) n = eX
    generalize cntS (fun t => bad (Ng n R Dlo ab w t) X n) R = b1 at c1 ⊢
    generalize cntS (Big n Dhi ab) R = A0 at c1
    have l2 : cntS P n + 1 ≤ 10 * (A0 + b1 + cntS S2 r + 1) + 1 :=
      Nat.le_trans l (Nat.succ_le_succ (Nat.mul_le_mul_left 10 (Nat.succ_le_succ (Nat.add_le_add_right c1 _))))
    generalize cntS P n = cp at l2
    generalize cntS S2 r = c2 at l2
    have e : 10 * (b1 + c2 + A0 + 2) + eX = (10 * (A0 + b1 + c2 + 1) + 1) + eX + 9 := by lib_nat
    rw [e]
    have e2 : cp + eX + 1 = (cp + 1) + eX := by lib_nat
    rw [e2]
    exact Nat.le_trans (Nat.add_le_add_right l2 eX) (Nat.le_add_right _ 9)

end LibAccDep3Fail

#print axioms LibAccDep3Fail.orR_intro
#print axioms LibAccDep3Fail.bad_two
#print axioms LibAccDep3Fail.ns_of
#print axioms LibAccDep3Fail.and_t
#print axioms LibAccDep3Fail.gsum_split
#print axioms LibAccDep3Fail.cX_split
#print axioms LibAccDep3Fail.cnt_or
#print axioms LibAccDep3Fail.pj
#print axioms LibAccDep3Fail.sm_of
#print axioms LibAccDep3Fail.big_f
#print axioms LibAccDep3Fail.dep3_fail
