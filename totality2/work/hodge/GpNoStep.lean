/-
  hodge/GpNoStep.lean — T41 cycle 1934 (goal G862b): the doubled family character
  G_p = 14p :: 2·F_p (F_p = FamBal.fam p i₀, p = 14a + v, v ∈ {3, 5}, p prime, F_p indecomposable at 14p)
  has no split step in the inductive closure of OpenCerts at m = 28p:
    no_step   for every A ∈ subs G_p, splitOK (28p) (units 28p) rec G_p A = false
  Proof. Write A ⊔ R for the splitting behind A (SubsSum.compl_spec), halve it to A₀ ⊔ B₀ ∈ splits Fq.
  s = ΣA mod 28p = 0: both parts balanced and nonempty, so one is {14p} (GpSplit.gp_split); then s = 14p
  (A = {14p}) or s = 14p·p mod 28p = 14p (R = {14p}, ΣF_p = 7p²), not 0.
  s ≠ 0: the completed part (28p − s) :: A is 2·((14p − s/2) :: A₀), balanced at 14p (GpSplit.half), so
  |A₀| ≤ 1 or |A₀| ≥ p (CosetSplitD.part_small); both contradict the length conditions |A|, |B| < p.
  Lean 4 core plus hodge/SubsSum, hodge/CosetSplitD, hodge/GpSplit; no axioms.
-/
import hodge.SubsSum
import hodge.CosetSplitD
import hodge.GpSplit

namespace GpNoStep
open FermatGens OpenCerts Indecomp QFamPrime GcdHand ModHand OrbitSum FamArith FamBal CosetSplitA SubsSum

theorem tsum_eq (m t : Nat) : ∀ L : List Nat, Indecomp.tsum m t L = FermatGens.tsum m t L
  | [] => rfl
  | x :: L => by
    show (t * x) % m + Indecomp.tsum m t L = (t * x) % m + FermatGens.tsum m t L
    rw [tsum_eq m t L]

theorem hodge_bal (m : Nat) (L : List Nat) : hodgeB m (FermatPrime.units m) L = bal m L := by
  unfold hodgeB bal
  apply all_congr
  intro t
  show Nat.beq (FermatGens.tsum m t L + FermatGens.tsum m t L) (L.length * m)
    = Nat.beq (Indecomp.tsum m t L + Indecomp.tsum m t L) (L.length * m)
  rw [tsum_eq]

theorem gs_map (g h : Nat → Nat) : ∀ L : List Nat, gs g (L.map h) = gs (fun x => g (h x)) L
  | [] => rfl
  | x :: L => by
    show g (h x) + gs g (L.map h) = g (h x) + gs (fun x => g (h x)) L
    rw [gs_map g h L]

theorem gs_dbl : ∀ L : List Nat, gs (fun x => 2 * x) L = gs (fun x => x) L + gs (fun x => x) L
  | [] => rfl
  | x :: L => by
    show 2 * x + gs (fun x => 2 * x) L = (x + gs (fun x => x) L) + (x + gs (fun x => x) L)
    rw [gs_dbl L]; lib_nat

theorem ble_le : ∀ a b : Nat, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_le a b h)

theorem lt_of_blt' {a b : Nat} (h : Nat.blt a b = true) : a < b := ble_le (a + 1) b h

theorem len_gs (L : List Nat) : L.length = gs (fun _ => 1) L := (CosetSplitA.gs_one L).symm

theorem ne_nil_of_gs (L L' : List Nat) (h : gs (fun _ => 1) L = gs (fun _ => 1) L') (hL : L ≠ []) : L' ≠ [] := by
  intro e
  rw [e] at h
  cases L with
  | nil => exact hL rfl
  | cons x l =>
    have h3 : 1 + gs (fun _ => 1) l = 0 := h
    have h2 : gs (fun _ => 1) l + 1 = 0 := by
      rw [show gs (fun _ => 1) l + 1 = 1 + gs (fun _ => 1) l by lib_nat]; exact h3
    exact Nat.noConfusion h2

theorem ne_of_isEmpty (L : List Nat) (h : L.isEmpty = false) : L ≠ [] := by
  intro e
  subst e
  exact Bool.noConfusion h

/-- the split step is false once both branches are excluded -/
theorem splitOK_false (m : Nat) (U : List Nat) (rec : List Nat → Bool) (c A : List Nat)
    (h0 : lsumN A % m = 0 → A ≠ [] → compl c A ≠ [] → hodgeB m U A = true → hodgeB m U (compl c A) = true → False)
    (h1 : Nat.blt (((m - lsumN A % m) :: A).length) c.length = true →
      Nat.blt (((lsumN A % m) :: compl c A).length) c.length = true →
      hodgeB m U ((m - lsumN A % m) :: A) = true → False) :
    splitOK m U rec c A = false := by
  show (if Nat.beq (lsumN A % m) 0 = true then
      (!A.isEmpty && !(compl c A).isEmpty && hodgeB m U A && hodgeB m U (compl c A) && rec A && rec (compl c A))
    else
      (Nat.blt ((m - lsumN A % m) :: A).length c.length && Nat.blt ((lsumN A % m) :: compl c A).length c.length &&
        hodgeB m U ((m - lsumN A % m) :: A) && hodgeB m U ((lsumN A % m) :: compl c A) &&
        rec ((m - lsumN A % m) :: A) && rec ((lsumN A % m) :: compl c A))) = false
  cases hs : Nat.beq (lsumN A % m) 0 with
  | true =>
    have e0 := beq_eq_h _ _ hs
    show (!A.isEmpty && !(compl c A).isEmpty && hodgeB m U A && hodgeB m U (compl c A) && rec A && rec (compl c A)) = false
    cases e1 : A.isEmpty <;> cases e2 : (compl c A).isEmpty <;> cases e3 : hodgeB m U A <;>
      cases e4 : hodgeB m U (compl c A) <;>
      first | rfl | exact (h0 e0 (ne_of_isEmpty A e1) (ne_of_isEmpty _ e2) e3 e4).elim
  | false =>
    show (Nat.blt ((m - lsumN A % m) :: A).length c.length && Nat.blt ((lsumN A % m) :: compl c A).length c.length &&
        hodgeB m U ((m - lsumN A % m) :: A) && hodgeB m U ((lsumN A % m) :: compl c A) &&
        rec ((m - lsumN A % m) :: A) && rec ((lsumN A % m) :: compl c A)) = false
    cases f1 : Nat.blt ((m - lsumN A % m) :: A).length c.length <;>
      cases f2 : Nat.blt ((lsumN A % m) :: compl c A).length c.length <;>
      cases f3 : hodgeB m U ((m - lsumN A % m) :: A) <;>
      first | rfl | exact (h1 f1 f2 f3).elim

theorem sum_lin : ∀ n, sumF (fun k => 1 + 14 * k) n = n + 14 * sumF (fun i => i) n
  | 0 => rfl
  | n + 1 => by
    show sumF (fun k => 1 + 14 * k) n + (1 + 14 * n) = (n + 1) + 14 * (sumF (fun i => i) n + n)
    rw [sum_lin n]; lib_nat

/-- Σ F_p = 7p², doubled -/
theorem sum_fam (p i0 : Nat) (hi : i0 < p) :
    gs (fun x => x) (fam p i0) + gs (fun x => x) (fam p i0) = 14 * (p * p) := by
  have eg := FamIndec3.gl_gs (fun x => x) (fun k => if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k) p
  have eg' : gs (fun x => x) (fam p i0)
      = sumF (fun k => if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k) p := eg
  rw [eg']
  have r := sumF_replace (fun k => if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k)
    (fun k => 1 + 14 * k) i0 (fun k hk => by
      show (if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k) = 1 + 14 * k
      cases e : Nat.beq k i0 with
      | true => exact absurd (beq_eq_h k i0 e) hk
      | false => rfl) p hi
  have e2 : (if Nat.beq i0 i0 = true then 1 + 14 * i0 + 6 * p else 1 + 14 * i0) = 1 + 14 * i0 + 6 * p := by
    rw [beq_refl_h i0] <;> rfl
  have r' : sumF (fun k => if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k) p + (1 + 14 * i0)
      = sumF (fun k => 1 + 14 * k) p + (1 + 14 * i0 + 6 * p) := by
    rw [← e2]; exact r
  generalize sumF (fun k => if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k) p = T at r' ⊢
  have hT : T = p + 14 * sumF (fun i => i) p + 6 * p := add_right_cancel' T _ (1 + 14 * i0) (by
    rw [r', sum_lin p]; lib_nat)
  have hS := sum_id p
  rw [hT]
  generalize sumF (fun i => i) p = S at hS ⊢
  calc p + 14 * S + 6 * p + (p + 14 * S + 6 * p) = 14 * (S + S + p) := by lib_nat
    _ = 14 * (p * p) := by rw [hS]

theorem odd_mul_mod (K j : Nat) (hK : 0 < K) : (K * (2 * j + 1)) % (K + K) = K := by
  have hKK : 0 < K + K := Nat.lt_of_lt_of_le hK (Nat.le_add_right K K)
  rw [show K * (2 * j + 1) = K + j * (K + K) by lib_nat, add_mul_mod' K (K + K) hKK j]
  exact mod_lt' K (K + K) (Nat.add_le_add_left hK K)

theorem dbl_mod (X Y : Nat) (hY : 0 < Y) : (2 * X) % (2 * Y) = 2 * (X % Y) := by
  have ⟨q, hq⟩ := div_mod Y hY (X + 1) X (Nat.lt_succ_self X)
  have hr : X % Y < Y := Nat.mod_lt _ hY
  generalize X % Y = r at hq hr ⊢
  have h2Y : 0 < 2 * Y := Nat.mul_pos (Nat.succ_pos 1) hY
  have hlt : 2 * r < 2 * Y := Nat.le_trans (Nat.le_succ _) (by
    show 2 * r + 1 + 1 ≤ 2 * Y
    rw [show 2 * r + 1 + 1 = (r + 1) + (r + 1) by lib_nat, show 2 * Y = Y + Y by lib_nat]
    exact Nat.add_le_add hr hr)
  rw [hq, show 2 * (r + Y * q) = 2 * r + q * (2 * Y) by lib_nat, add_mul_mod' _ _ h2Y q]
  exact mod_lt' _ _ hlt

/-- **G862b: G_p has no split step.** -/
theorem no_step (a v i0 x0 k : Nat) (ek : k = 7 * (14 * a + v)) (hv : v = 3 ∨ v = 5)
    (hpr : ∀ d, d ∣ (14 * a + v) → d = 1 ∨ d = 14 * a + v) (h14 : Nat.gcd 14 (14 * a + v) = 1)
    (hi : i0 < 14 * a + v) (hx : 1 + 14 * i0 = (14 * a + v) * x0)
    (hF : indec (k + k) (fam (14 * a + v) i0) = true) (rec : List Nat → Bool) (A : List Nat)
    (hA : A ∈ subs ((k + k) :: (fam (14 * a + v) i0).map (fun x => 2 * x))) :
    splitOK ((k + k) + (k + k)) (FermatPrime.units ((k + k) + (k + k))) rec
      ((k + k) :: (fam (14 * a + v) i0).map (fun x => 2 * x)) A = false := by
  have hp : 0 < 14 * a + v := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have hk0 : 0 < k := by rw [ek]; exact Nat.mul_pos (Nat.succ_pos 6) hp
  have hkk : 0 < k + k := Nat.lt_of_lt_of_le hk0 (Nat.le_add_right k k)
  have ekk : k + k = 14 * (14 * a + v) := by rw [ek]; lib_nat
  have ec : (k + k) :: (fam (14 * a + v) i0).map (fun x => 2 * x) = (Fq (14 * a + v) i0).map (fun x => 2 * x) := by
    show (k + k) :: _ = (2 * (7 * (14 * a + v))) :: _
    rw [ek, show 2 * (7 * (14 * a + v)) = 7 * (14 * a + v) + 7 * (14 * a + v) by lib_nat]
  have ⟨R, hR, hBR⟩ := compl_spec _ A hA
  have hR' := hR
  rw [ec, APPairIrrGen.splits_eq, APPairIrrGen.splits_map] at hR
  have ⟨A0, B0, h0, eA, eR⟩ := GpSplit.mem_mapP (fun x => 2 * x) _ A R hR
  rw [← APPairIrrGen.splits_eq] at h0
  have hsum : ∀ f : Nat → Nat, gs f A0 + gs f B0 = gs f (Fq (14 * a + v) i0) := fun f => SubsSum.splits_gs f _ _ _ h0
  have hmem := (Q4Conv.splits_props _ _ _ h0).2.1
  have tI := tot_isp a v i0 hv hi
  have tH := tot_ih a v i0 hv hi
  have tO := tot_io a v i0 hv hi
  have hδ : gs (isp (14 * a + v) i0) A0 ≤ 1 :=
    Nat.le.intro (k := gs (isp (14 * a + v) i0) B0) (by rw [hsum]; exact tI)
  have hη : gs (ih (14 * a + v)) A0 ≤ 1 :=
    Nat.le.intro (k := gs (ih (14 * a + v)) B0) (by rw [hsum]; exact tH)
  have hn : gs (io (14 * a + v) i0) A0 + 1 ≤ 14 * a + v := Nat.le.intro (k := gs (io (14 * a + v) i0) B0) (by
    rw [show gs (io (14 * a + v) i0) A0 + 1 + gs (io (14 * a + v) i0) B0
        = gs (io (14 * a + v) i0) A0 + gs (io (14 * a + v) i0) B0 + 1 by lib_nat, hsum]
    exact tO)
  have lF : (Fq (14 * a + v) i0).length = 14 * a + v + 1 := by
    rw [← len_counts (14 * a + v) i0 (Fq (14 * a + v) i0), tI, tH, tO]
  have lAB : A0.length + B0.length = 14 * a + v + 1 := by
    rw [len_gs A0, len_gs B0, hsum, ← len_gs, lF]
  have lA : A.length = A0.length := by
    rw [eA, len_gs (List.map (fun x => 2 * x) A0), len_gs A0, gs_map]
  have lB : (compl ((k + k) :: (fam (14 * a + v) i0).map (fun x => 2 * x)) A).length = B0.length := by
    rw [len_gs (compl _ A), hBR (fun _ => 1), eR, gs_map, len_gs B0]
  have lc : ((k + k) :: (fam (14 * a + v) i0).map (fun x => 2 * x)).length = 14 * a + v + 1 := by
    rw [ec, len_gs (List.map (fun x => 2 * x) (Fq (14 * a + v) i0)), gs_map, ← len_gs (Fq (14 * a + v) i0), lF]
  apply splitOK_false
  · intro hs0 hAn hBn hhA hhB
    rw [hodge_bal] at hhA
    rw [hodgeB_congr _ _ _ R hBR, hodge_bal] at hhB
    have hRn : R ≠ [] := ne_nil_of_gs _ _ (hBR (fun _ => 1)) hBn
    have hlt : k + k < (k + k) + (k + k) := Nat.add_le_add_left hkk (k + k)
    rcases GpSplit.gp_split k hk0 (fam (14 * a + v) i0) A R hF hR' hhA hhB hAn hRn with e | e
    · rw [e] at hs0
      have e2 : lsumN [k + k] % ((k + k) + (k + k)) = k + k := by
        show (k + k + 0) % ((k + k) + (k + k)) = k + k
        exact mod_lt' _ _ hlt
      rw [e2] at hs0
      rw [hs0] at hkk
      exact Nat.lt_irrefl 0 hkk
    · have hsA := SubsSum.splits_gs (fun x => x) _ _ _ hR'
      rw [e] at hsA
      have e3 : gs (fun x => x) ((fam (14 * a + v) i0).map (fun x => 2 * x)) = gs (fun x => 2 * x) (fam (14 * a + v) i0) :=
        gs_map _ _ _
      have hc : gs (fun x => x) ((k + k) :: (fam (14 * a + v) i0).map (fun x => 2 * x))
          = (k + k) + (k + k) * (14 * a + v) := by
        show (k + k) + gs (fun x => x) ((fam (14 * a + v) i0).map (fun x => 2 * x)) = _
        rw [e3, gs_dbl, sum_fam _ _ hi, ek]; lib_nat
      have hAs : gs (fun x => x) A = (k + k) * (14 * a + v) := add_right_cancel' _ _ (k + k) (by
        rw [show gs (fun x => x) A + (k + k) = gs (fun x => x) A + gs (fun x => x) [k + k] from rfl, hsA, hc]
        lib_nat)
      have hodd : ∃ j, 14 * a + v = 2 * j + 1 := by
        rcases hv with h | h
        · subst h; exact ⟨7 * a + 1, by lib_nat⟩
        · subst h; exact ⟨7 * a + 2, by lib_nat⟩
      have ⟨j, hj⟩ := hodd
      rw [lsum_gs, hAs, hj, odd_mul_mod (k + k) j hkk] at hs0
      rw [hs0] at hkk
      exact Nat.lt_irrefl 0 hkk
  · intro hlA hlB hhA2
    have hlA' : A.length + 1 < ((k + k) :: (fam (14 * a + v) i0).map (fun x => 2 * x)).length :=
      lt_of_blt' hlA
    have hlB' : (compl ((k + k) :: (fam (14 * a + v) i0).map (fun x => 2 * x)) A).length + 1
        < ((k + k) :: (fam (14 * a + v) i0).map (fun x => 2 * x)).length := lt_of_blt' hlB
    rw [lA, lc] at hlA'
    rw [lB, lc] at hlB'
    have hA0 : A0.length < 14 * a + v := Nat.lt_of_succ_lt_succ hlA'
    have hB0 : B0.length < 14 * a + v := Nat.lt_of_succ_lt_succ hlB'
    rw [hodge_bal] at hhA2
    have hX : lsumN A = 2 * gs (fun x => x) A0 := by
      rw [lsum_gs, eA]
      have e3 : gs (fun x => x) (A0.map (fun x => 2 * x)) = gs (fun x => 2 * x) A0 := gs_map _ _ _
      rw [e3, gs_dbl]; lib_nat
    have hsd : lsumN A % ((k + k) + (k + k)) = 2 * (gs (fun x => x) A0 % (k + k)) := by
      rw [hX, show (k + k) + (k + k) = 2 * (k + k) by lib_nat, dbl_mod _ _ hkk]
    rw [hsd, eA] at hhA2
    have hslt : gs (fun x => x) A0 % (k + k) < k + k := Nat.mod_lt _ hkk
    have ⟨q, hq⟩ := div_mod (k + k) hkk (gs (fun x => x) A0 + 1) (gs (fun x => x) A0) (Nat.lt_succ_self _)
    generalize gs (fun x => x) A0 % (k + k) = s' at hhA2 hslt hq
    have es := sub_add' s' (k + k) (Nat.le_of_lt hslt)
    have hms : (k + k) + (k + k) - 2 * s' = 2 * (k + k - s') := by
      generalize k + k - s' = d at es ⊢
      rw [← es, show d + s' + (d + s') = 2 * d + 2 * s' by lib_nat]
      exact add_sub' (2 * d) (2 * s')
    rw [hms] at hhA2
    have hb2 : bal ((k + k) + (k + k)) (((k + k - s') :: A0).map (fun x => 2 * x)) = true := hhA2
    have hb := GpSplit.half k hk0 _ hb2
    have hs14 : ((k + k - s') + gs (fun x => x) A0) % 14 = 0 := by
      rw [hq]
      generalize k + k - s' = d at es ⊢
      rw [show d + (s' + (k + k) * q) = (d + s') + (k + k) * q by lib_nat, es, ekk,
        show 14 * (14 * a + v) + 14 * (14 * a + v) * q = 0 + ((14 * a + v) * (1 + q)) * 14 by lib_nat,
        add_mul_mod' 0 14 (Nat.succ_pos 13)] <;> rfl
    rw [ekk] at hb hs14
    rcases CosetSplitD.part_small a v i0 x0 hv hpr h14 hi hx A0 hmem hδ hη hn _ hs14 hb with h | h
    · have h2 : A0.length + B0.length ≤ 1 + B0.length := Nat.add_le_add_right h _
      rw [lAB, show 1 + B0.length = B0.length + 1 by lib_nat] at h2
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_of_succ_le_succ h2) hB0)
    · exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h hA0)

end GpNoStep

#print axioms GpNoStep.tsum_eq
#print axioms GpNoStep.hodge_bal
#print axioms GpNoStep.gs_map
#print axioms GpNoStep.gs_dbl
#print axioms GpNoStep.ble_le
#print axioms GpNoStep.lt_of_blt'
#print axioms GpNoStep.len_gs
#print axioms GpNoStep.ne_nil_of_gs
#print axioms GpNoStep.ne_of_isEmpty
#print axioms GpNoStep.splitOK_false
#print axioms GpNoStep.sum_lin
#print axioms GpNoStep.sum_fam
#print axioms GpNoStep.odd_mul_mod
#print axioms GpNoStep.dbl_mod
#print axioms GpNoStep.no_step
