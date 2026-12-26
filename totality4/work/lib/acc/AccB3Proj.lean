/-
  lib/acc/AccB3Proj.lean — T46 shared library, P vs NP cell 5' (round 967, W66quad Q6 part 2). **Bit 2 of the count is
  a projection of Sig3Lang.** As AccB2Proj with the 3-bit counter ctr3 of AccB3Sig3: the template tmplB3 n fills to
  unitX x n ++ ctr3 n (tmplB3_fill), every literal has tag < 6 and index <= n (Bd3, ctr3_bd), so the instance is
  well formed when n + 6 <= 2^W (wfB3), and every decider L of Sig3Lang satisfies
  L (fill x (cst (hdr W) ++ tCnfB W (tmplB3 n))) = b3f (cX x n) (b3_proj). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB3Sig3
import lib.acc.AccB2Proj
namespace LibAccB3Proj
set_option autoImplicit false
open LibAccCoEdCnf (Lit cnfT unitX)
open LibAccNechCount (rng)
open LibAccBinCnf (TLit fillLit fill cst tCnfB cLit map_app map_map map_id' fill_cst fill_cnf encCnfB)
open LibAccSig3Bin (Sig3True Sig3Lang encSig3 hdr WF AllF enc_inj mem_mapB_inv)
open LibAccB2Cnf (cX g3 fa fb)
open LibAccB2Proj (allF_app lang_iff)
open LibAccB3Sig3 (fd fc stp3 steps3 ctr3 sig3_b3)
open LibAccB3Nz (b3f)
open LibAccMcsp (Mem mapB)

def tmplB3 (n : Nat) : List (List TLit) :=
  mapB (fun p => [((.inr p : Bool ⊕ Nat), (0, p))]) (rng n) ++ mapB (mapB cLit) (ctr3 n)

theorem tmplB3_fill (x : Nat → Bool) (n : Nat) : mapB (mapB (fillLit x)) (tmplB3 n) = unitX x n ++ ctr3 n := by
  rw [tmplB3, map_app, map_map, map_map]
  have e1 : mapB (fun c => mapB (fillLit x) (mapB cLit c)) (ctr3 n) = ctr3 n :=
    map_id' _ (fun c => by rw [map_map]; exact map_id' _ (fun _ => rfl) c) _
  rw [e1]; rfl

theorem encB3_fill (x : Nat → Bool) (n W : Nat) :
    encSig3 W (unitX x n ++ ctr3 n) = fill x (cst (hdr W) ++ tCnfB W (tmplB3 n)) := by
  rw [LibAccSig3Bin.fill_app, fill_cst, fill_cnf, tmplB3_fill]; rfl

/-- Literal bound: tag < 6, index < n + 1. -/
def Bd3 (n : Nat) (l : Lit) : Prop := l.2.1 < 6 ∧ l.2.2 < n + 1

theorem g3_bd3 (n : Nat) (f : Bool → Bool → Bool → Bool) (p q s r : Nat × Nat)
    (hp : p.1 < 6 ∧ p.2 < n + 1) (hq : q.1 < 6 ∧ q.2 < n + 1) (hs : s.1 < 6 ∧ s.2 < n + 1) (hr : r.1 < 6 ∧ r.2 < n + 1) :
    AllF (Bd3 n) (g3 f p q s r) := by
  intro c hc l hl
  rcases hc with e | e | e | e | e | e | e | e | e <;>
    first
    | (rw [e] at hl; rcases hl with h | h | h | h | h <;> first | (rw [h]; assumption) | exact nomatch h)
    | exact nomatch e

theorem steps3_bd (n : Nat) : ∀ j, j ≤ n → AllF (Bd3 n) (steps3 j)
  | 0, _ => fun _ hc => nomatch hc
  | j + 1, hj => by
    have hj' : j < n + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_trans hj (Nat.le_succ n))
    have hj1 : j + 1 < n + 1 := Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj)
    have t0 : (0 : Nat) < 6 := by decide
    have t2 : (2 : Nat) < 6 := by decide
    have t3 : (3 : Nat) < 6 := by decide
    have t4 : (4 : Nat) < 6 := by decide
    have t5 : (5 : Nat) < 6 := by decide
    exact allF_app _ _ _ (steps3_bd n j (Nat.le_of_succ_le hj))
      (allF_app _ _ _ (g3_bd3 n fa (2, j) (3, j) (0, j) (2, j + 1) ⟨t2, hj'⟩ ⟨t3, hj'⟩ ⟨t0, hj'⟩ ⟨t2, hj1⟩)
        (allF_app _ _ _ (g3_bd3 n fb (2, j) (3, j) (0, j) (3, j + 1) ⟨t2, hj'⟩ ⟨t3, hj'⟩ ⟨t0, hj'⟩ ⟨t3, hj1⟩)
          (allF_app _ _ _ (g3_bd3 n fd (2, j) (2, j) (0, j) (5, j) ⟨t2, hj'⟩ ⟨t2, hj'⟩ ⟨t0, hj'⟩ ⟨t5, hj'⟩)
            (g3_bd3 n fc (4, j) (3, j) (5, j) (4, j + 1) ⟨t4, hj'⟩ ⟨t3, hj'⟩ ⟨t5, hj'⟩ ⟨t4, hj1⟩))))

theorem unit_bd3 (x : Nat → Bool) (n : Nat) : AllF (Bd3 n) (unitX x n) := by
  intro c hc l hl
  obtain ⟨p, hp, e⟩ := mem_mapB_inv _ c _ hc
  rw [e] at hl
  rcases hl with h | h
  · rw [h]; exact ⟨show 0 < 6 by decide, Nat.lt_succ_of_lt (LibAccCoEdCnf.rngM_lt n p hp)⟩
  · exact nomatch h

theorem ctr3_bd (n : Nat) : AllF (Bd3 n) (ctr3 n) := by
  intro c hc l hl
  rcases hc with e | e | e | h
  · rw [e] at hl; rcases hl with h | h
    · rw [h]; exact ⟨show 2 < 6 by decide, Nat.succ_pos n⟩
    · exact nomatch h
  · rw [e] at hl; rcases hl with h | h
    · rw [h]; exact ⟨show 3 < 6 by decide, Nat.succ_pos n⟩
    · exact nomatch h
  · rw [e] at hl; rcases hl with h | h
    · rw [h]; exact ⟨show 4 < 6 by decide, Nat.succ_pos n⟩
    · exact nomatch h
  · rcases LibAccMcsp.mem_app c _ _ h with h1 | h1
    · exact steps3_bd n n (Nat.le_refl n) c h1 l hl
    · rcases h1 with e | e
      · rw [e] at hl; rcases hl with h | h
        · rw [h]; exact ⟨show 4 < 6 by decide, Nat.lt_succ_self n⟩
        · exact nomatch h
      · exact nomatch e

theorem wfB3 (x : Nat → Bool) (n W : Nat) (hW : n + 6 ≤ 2 ^ W) : WF W (unitX x n ++ ctr3 n) := by
  intro c hc l hl
  have hb := allF_app _ _ _ (unit_bd3 x n) (ctr3_bd n) c hc l hl
  exact ⟨Nat.lt_of_lt_of_le hb.1 (Nat.le_trans (Nat.le_add_left 6 n) hW),
    Nat.lt_of_lt_of_le hb.2 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right n 5)) hW)⟩

/-- **Any decider of Sig3Lang computes bit 2 of the count on the projection fill x tB3.** -/
theorem b3_proj (L : List Bool → Bool) (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true))
    (x : Nat → Bool) (n W : Nat) (hW : n + 6 ≤ 2 ^ W) :
    L (fill x (cst (hdr W) ++ tCnfB W (tmplB3 n))) = b3f (cX x n) := by
  rw [← encB3_fill]
  have hi := lang_iff W _ (wfB3 x n W hW)
  have hs := sig3_b3 x n
  cases hb : b3f (cX x n) with
  | true => exact (hL _).2 (hi.2 (hs.2 hb))
  | false =>
    cases hl : L (encSig3 W (unitX x n ++ ctr3 n)) with
    | false => rfl
    | true => rw [← hb]; exact (hs.1 (hi.1 ((hL _).1 hl))).symm

end LibAccB3Proj

#print axioms LibAccB3Proj.tmplB3
#print axioms LibAccB3Proj.tmplB3_fill
#print axioms LibAccB3Proj.encB3_fill
#print axioms LibAccB3Proj.Bd3
#print axioms LibAccB3Proj.g3_bd3
#print axioms LibAccB3Proj.steps3_bd
#print axioms LibAccB3Proj.unit_bd3
#print axioms LibAccB3Proj.ctr3_bd
#print axioms LibAccB3Proj.wfB3
#print axioms LibAccB3Proj.b3_proj
