/-
  lib/acc/AccBkProj.lean — T46 shared library, P vs NP cell 5' (round 974, W66deg D5a). **Bit j of the count is a
  projection of Sig3Lang.** As AccB3Proj with the (j+1)-bit counter ctrK of AccCtrK: the template tmplBk j n fills to
  unitX x n ++ ctrK j n (tmplBk_fill), every literal has tag < 2j + 4 and index <= n (BdK, ctrK_bd), so the instance
  is well formed when n + 2j + 4 <= 2^W (wfBk), and every decider L of Sig3Lang satisfies
  L (fill x (cst (hdr W) ++ tCnfB W (tmplBk j n))) = bk j (cX x n) (bk_proj). Lean 4 core only, proofs by hand,
  no axioms.
-/
import lib.acc.AccCtrK
import lib.acc.AccB2Proj
namespace LibAccBkProj
set_option autoImplicit false
open LibAccCoEdCnf (Lit cnfT unitX)
open LibAccNechCount (rng)
open LibAccBinCnf (TLit fillLit fill cst tCnfB cLit map_app map_map map_id' fill_cst fill_cnf encCnfB)
open LibAccSig3Bin (Sig3True Sig3Lang encSig3 hdr WF AllF enc_inj mem_mapB_inv)
open LibAccB2Cnf (cX g3)
open LibAccB2Proj (allF_app lang_iff)
open LibAccCtrK (bt cv fa2 fd2 gi lay stepsK initK ctrK sig3_bk)
open LibAccBkNz (bk)
open LibAccMcsp (Mem mapB)

def tmplBk (j n : Nat) : List (List TLit) :=
  mapB (fun p => [((.inr p : Bool ⊕ Nat), (0, p))]) (rng n) ++ mapB (mapB cLit) (ctrK j n)

theorem tmplBk_fill (x : Nat → Bool) (j n : Nat) : mapB (mapB (fillLit x)) (tmplBk j n) = unitX x n ++ ctrK j n := by
  rw [tmplBk, map_app, map_map, map_map]
  have e1 : mapB (fun c => mapB (fillLit x) (mapB cLit c)) (ctrK j n) = ctrK j n :=
    map_id' _ (fun c => by rw [map_map]; exact map_id' _ (fun _ => rfl) c) _
  rw [e1]; rfl

theorem encBk_fill (x : Nat → Bool) (j n W : Nat) :
    encSig3 W (unitX x n ++ ctrK j n) = fill x (cst (hdr W) ++ tCnfB W (tmplBk j n)) := by
  rw [LibAccSig3Bin.fill_app, fill_cst, fill_cnf, tmplBk_fill]; rfl

/-- Literal bound: tag < T, index < n + 1. -/
def BdK (T n : Nat) (l : Lit) : Prop := l.2.1 < T ∧ l.2.2 < n + 1

theorem g3_bdK (T n : Nat) (f : Bool → Bool → Bool → Bool) (p q s r : Nat × Nat)
    (hp : p.1 < T ∧ p.2 < n + 1) (hq : q.1 < T ∧ q.2 < n + 1) (hs : s.1 < T ∧ s.2 < n + 1) (hr : r.1 < T ∧ r.2 < n + 1) :
    AllF (BdK T n) (g3 f p q s r) := by
  intro c hc l hl
  rcases hc with e | e | e | e | e | e | e | e | e <;>
    first
    | (rw [e] at hl; rcases hl with h | h | h | h | h <;> first | (rw [h]; assumption) | exact nomatch h)
    | exact nomatch e

theorem bt_lt (i j t : Nat) (h : i ≤ j) : (bt i t).1 < j + j + 4 :=
  Nat.lt_succ_of_le (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h h) 2) 1 |> fun e => Nat.le_trans
    (Nat.le_succ _) e)

theorem cv_lt (j t : Nat) : ∀ i, i ≤ j + 1 → (cv i t).1 < j + j + 4
  | 0, _ => Nat.succ_pos _
  | i + 1, h => by
    have hi : i ≤ j := Nat.le_of_succ_le_succ h
    show i + i + 3 < j + j + 4
    exact Nat.lt_succ_of_le (Nat.add_le_add_right (Nat.add_le_add hi hi) 3)

theorem cv_snd (t : Nat) : ∀ i, (cv i t).2 = t
  | 0 => rfl
  | _ + 1 => rfl

theorem lay_bd (j n p : Nat) (hp : p < n) : ∀ k, k ≤ j + 1 → AllF (BdK (j + j + 4) n) (lay k p)
  | 0, _ => fun _ hc => nomatch hc
  | k + 1, hk => by
    have hkj : k ≤ j := Nat.le_of_succ_le_succ hk
    have i0 : p < n + 1 := Nat.lt_succ_of_lt hp
    have i1 : p + 1 < n + 1 := Nat.succ_lt_succ hp
    exact allF_app _ _ _ (lay_bd j n p hp k (Nat.le_trans (Nat.le_succ k) hk))
      (allF_app _ _ _
        (g3_bdK _ n fa2 (bt k p) (bt k p) (cv k p) (bt k (p + 1)) ⟨bt_lt k j p hkj, i0⟩ ⟨bt_lt k j p hkj, i0⟩
          ⟨cv_lt j p k (Nat.le_trans hkj (Nat.le_succ j)), by rw [cv_snd]; exact i0⟩ ⟨bt_lt k j (p + 1) hkj, i1⟩)
        (g3_bdK _ n fd2 (bt k p) (bt k p) (cv k p) (cv (k + 1) p) ⟨bt_lt k j p hkj, i0⟩ ⟨bt_lt k j p hkj, i0⟩
          ⟨cv_lt j p k (Nat.le_trans hkj (Nat.le_succ j)), by rw [cv_snd]; exact i0⟩ ⟨cv_lt j p (k + 1) hk, i0⟩))

theorem steps_bd (j n : Nat) : ∀ p, p ≤ n → AllF (BdK (j + j + 4) n) (stepsK (j + 1) p)
  | 0, _ => fun _ hc => nomatch hc
  | p + 1, hp => allF_app _ _ _ (steps_bd j n p (Nat.le_of_succ_le hp))
      (lay_bd j n p (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) hp) (j + 1) (Nat.le_refl _))

theorem init_bd (j n : Nat) : ∀ k, k ≤ j + 1 → AllF (BdK (j + j + 4) n) (initK k)
  | 0, _ => fun _ hc => nomatch hc
  | k + 1, hk => by
    refine allF_app _ _ _ (init_bd j n k (Nat.le_of_succ_le hk)) ?_
    intro c hc l hl
    rcases hc with e | e
    · rw [e] at hl; rcases hl with h | h
      · rw [h]; exact ⟨bt_lt k j 0 (Nat.le_of_succ_le_succ hk), Nat.succ_pos n⟩
      · exact nomatch h
    · exact nomatch e

theorem unit_bdK (T : Nat) (hT : 0 < T) (x : Nat → Bool) (n : Nat) : AllF (BdK T n) (unitX x n) := by
  intro c hc l hl
  obtain ⟨p, hp, e⟩ := mem_mapB_inv _ c _ hc
  rw [e] at hl
  rcases hl with h | h
  · rw [h]; exact ⟨hT, Nat.lt_succ_of_lt (LibAccCoEdCnf.rngM_lt n p hp)⟩
  · exact nomatch h

theorem ctrK_bd (j n : Nat) : AllF (BdK (j + j + 4) n) (ctrK j n) := by
  refine allF_app _ _ _ (init_bd j n (j + 1) (Nat.le_refl _)) (allF_app _ _ _ (steps_bd j n n (Nat.le_refl n)) ?_)
  intro c hc l hl
  rcases hc with e | e
  · rw [e] at hl; rcases hl with h | h
    · rw [h]; exact ⟨bt_lt j j n (Nat.le_refl j), Nat.lt_succ_self n⟩
    · exact nomatch h
  · exact nomatch e

theorem wfBk (x : Nat → Bool) (j n W : Nat) (hW : n + (j + j + 4) ≤ 2 ^ W) : WF W (unitX x n ++ ctrK j n) := by
  intro c hc l hl
  have hb := allF_app _ _ _ (unit_bdK (j + j + 4) (Nat.succ_pos _) x n) (ctrK_bd j n) c hc l hl
  exact ⟨Nat.lt_of_lt_of_le hb.1 (Nat.le_trans (Nat.le_add_left _ n) hW),
    Nat.lt_of_lt_of_le hb.2 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right n (j + j + 3))) hW)⟩

/-- **Any decider of Sig3Lang computes bit j of the count on the projection fill x (tmplBk j n).** -/
theorem bk_proj (L : List Bool → Bool) (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true))
    (x : Nat → Bool) (j n W : Nat) (hW : n + (j + j + 4) ≤ 2 ^ W) :
    L (fill x (cst (hdr W) ++ tCnfB W (tmplBk j n))) = bk j (cX x n) := by
  rw [← encBk_fill]
  have hi := lang_iff W _ (wfBk x j n W hW)
  have hs := sig3_bk x j n
  cases hb : bk j (cX x n) with
  | true => exact (hL _).2 (hi.2 (hs.2 hb))
  | false =>
    cases hl : L (encSig3 W (unitX x n ++ ctrK j n)) with
    | false => rfl
    | true => rw [← hb]; exact (hs.1 (hi.1 ((hL _).1 hl))).symm

end LibAccBkProj

#print axioms LibAccBkProj.tmplBk
#print axioms LibAccBkProj.tmplBk_fill
#print axioms LibAccBkProj.encBk_fill
#print axioms LibAccBkProj.BdK
#print axioms LibAccBkProj.g3_bdK
#print axioms LibAccBkProj.bt_lt
#print axioms LibAccBkProj.cv_lt
#print axioms LibAccBkProj.cv_snd
#print axioms LibAccBkProj.lay_bd
#print axioms LibAccBkProj.steps_bd
#print axioms LibAccBkProj.init_bd
#print axioms LibAccBkProj.unit_bdK
#print axioms LibAccBkProj.ctrK_bd
#print axioms LibAccBkProj.wfBk
#print axioms LibAccBkProj.bk_proj
