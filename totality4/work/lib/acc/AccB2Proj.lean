/-
  lib/acc/AccB2Proj.lean — T46 shared library, P vs NP cell 5' (round 701). **Bit 1 of the count is a projection of
  Sig3Lang.** The template tmplB n (unit clauses with sign = input bit p, then the constant counter CNF ctr n) fills to
  unitX x n ++ ctr n (tmplB_fill), so encSig3 W (unitX x n ++ ctr n) = fill x tB with tB = cst (hdr W) ++
  tCnfB W (tmplB n), every bit a constant or an input bit (encB_fill). The instance is well-formed when n + 4 <= 2^W
  (wfB). Hence every decider L of Sig3Lang satisfies L (fill x tB) = bit1 (cX x n) (b2_proj).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Sig3
namespace LibAccB2Proj
set_option autoImplicit false
open LibAccCoEdCnf (Lit cnfT unitX)
open LibAccNechCount (rng)
open LibAccBinCnf (TLit fillLit fill cst tCnfB cLit map_app map_map map_id' fill_cst fill_cnf encCnfB)
open LibAccB2Forms (bit1)
open LibAccSig3Bin (Sig3True Sig3Lang encSig3 hdr WF AllF enc_inj mem_mapB_inv)
open LibAccB2Cnf (cX g3 fa fb steps ctr)
open LibAccB2Sig3 (sig3_b2)
open LibAccMcsp (Mem mapB)

def tmplB (n : Nat) : List (List TLit) :=
  mapB (fun p => [((.inr p : Bool ⊕ Nat), (0, p))]) (rng n) ++ mapB (mapB cLit) (ctr n)

theorem tmplB_fill (x : Nat → Bool) (n : Nat) : mapB (mapB (fillLit x)) (tmplB n) = unitX x n ++ ctr n := by
  rw [tmplB, map_app, map_map, map_map]
  have e1 : mapB (fun c => mapB (fillLit x) (mapB cLit c)) (ctr n) = ctr n :=
    map_id' _ (fun c => by rw [map_map]; exact map_id' _ (fun _ => rfl) c) _
  rw [e1]; rfl

theorem encB_fill (x : Nat → Bool) (n W : Nat) :
    encSig3 W (unitX x n ++ ctr n) = fill x (cst (hdr W) ++ tCnfB W (tmplB n)) := by
  rw [LibAccSig3Bin.fill_app, fill_cst, fill_cnf, tmplB_fill]; rfl

/-- Literal bound: tag < 4, index < n + 1. -/
def Bd (n : Nat) (l : Lit) : Prop := l.2.1 < 4 ∧ l.2.2 < n + 1

theorem g3_bd (n : Nat) (f : Bool → Bool → Bool → Bool) (p q s r : Nat × Nat)
    (hp : p.1 < 4 ∧ p.2 < n + 1) (hq : q.1 < 4 ∧ q.2 < n + 1) (hs : s.1 < 4 ∧ s.2 < n + 1) (hr : r.1 < 4 ∧ r.2 < n + 1) :
    AllF (Bd n) (g3 f p q s r) := by
  intro c hc l hl
  rcases hc with e | e | e | e | e | e | e | e | e <;>
    first
    | (rw [e] at hl; rcases hl with h | h | h | h | h <;> first | (rw [h]; assumption) | exact nomatch h)
    | exact nomatch e

theorem allF_app (P : Lit → Prop) (f g : List (List Lit)) (hf : AllF P f) (hg : AllF P g) : AllF P (f ++ g) :=
  fun c hc => (LibAccMcsp.mem_app c f g hc).elim (hf c) (hg c)

theorem steps_bd (n : Nat) : ∀ j, j ≤ n → AllF (Bd n) (steps j)
  | 0, _ => fun _ hc => nomatch hc
  | j + 1, hj => by
    have hj' : j < n + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_trans hj (Nat.le_succ n))
    have hj1 : j + 1 < n + 1 := Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj)
    have t0 : (0 : Nat) < 4 := by decide
    have t2 : (2 : Nat) < 4 := by decide
    have t3 : (3 : Nat) < 4 := by decide
    exact allF_app _ _ _ (steps_bd n j (Nat.le_of_succ_le hj))
      (allF_app _ _ _ (g3_bd n fa (2, j) (3, j) (0, j) (2, j + 1) ⟨t2, hj'⟩ ⟨t3, hj'⟩ ⟨t0, hj'⟩ ⟨t2, hj1⟩)
        (g3_bd n fb (2, j) (3, j) (0, j) (3, j + 1) ⟨t2, hj'⟩ ⟨t3, hj'⟩ ⟨t0, hj'⟩ ⟨t3, hj1⟩))

theorem unit_bd (x : Nat → Bool) (n : Nat) : AllF (Bd n) (unitX x n) := by
  intro c hc l hl
  obtain ⟨p, hp, e⟩ := mem_mapB_inv _ c _ hc
  rw [e] at hl
  rcases hl with h | h
  · rw [h]; exact ⟨show 0 < 4 by decide, Nat.lt_succ_of_lt (LibAccCoEdCnf.rngM_lt n p hp)⟩
  · exact nomatch h

theorem ctr_bd (n : Nat) : AllF (Bd n) (ctr n) := by
  intro c hc l hl
  rcases hc with e | e | h
  · rw [e] at hl; rcases hl with h | h
    · rw [h]; exact ⟨show 2 < 4 by decide, Nat.succ_pos n⟩
    · exact nomatch h
  · rw [e] at hl; rcases hl with h | h
    · rw [h]; exact ⟨show 3 < 4 by decide, Nat.succ_pos n⟩
    · exact nomatch h
  · rcases LibAccMcsp.mem_app c _ _ h with h1 | h1
    · exact steps_bd n n (Nat.le_refl n) c h1 l hl
    · rcases h1 with e | e
      · rw [e] at hl; rcases hl with h | h
        · rw [h]; exact ⟨show 3 < 4 by decide, Nat.lt_succ_self n⟩
        · exact nomatch h
      · exact nomatch e

theorem wfB (x : Nat → Bool) (n W : Nat) (hW : n + 4 ≤ 2 ^ W) : WF W (unitX x n ++ ctr n) := by
  intro c hc l hl
  have hb := allF_app _ _ _ (unit_bd x n) (ctr_bd n) c hc l hl
  exact ⟨Nat.lt_of_lt_of_le hb.1 (Nat.le_trans (Nat.le_add_left 4 n) hW),
    Nat.lt_of_lt_of_le hb.2 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right n 3)) hW)⟩

theorem lang_iff (W : Nat) (f : List (List Lit)) (hf : WF W f) : Sig3Lang (encSig3 W f) ↔ Sig3True f :=
  ⟨fun ⟨W', f', hf', e, ht⟩ => by
    obtain ⟨_, e2⟩ := enc_inj W W' f f' hf hf' e
    rw [e2]; exact ht,
   fun ht => ⟨W, f, hf, rfl, ht⟩⟩

/-- **Any decider of Sig3Lang computes bit 1 of the count on the projection fill x tB.** -/
theorem b2_proj (L : List Bool → Bool) (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true))
    (x : Nat → Bool) (n W : Nat) (hW : n + 4 ≤ 2 ^ W) :
    L (fill x (cst (hdr W) ++ tCnfB W (tmplB n))) = bit1 (cX x n) := by
  rw [← encB_fill]
  have hi := lang_iff W _ (wfB x n W hW)
  have hs := sig3_b2 x n
  cases hb : bit1 (cX x n) with
  | true => exact (hL _).2 (hi.2 (hs.2 hb))
  | false =>
    cases hl : L (encSig3 W (unitX x n ++ ctr n)) with
    | false => rfl
    | true => rw [← hb]; exact (hs.1 (hi.1 ((hL _).1 hl))).symm

end LibAccB2Proj

#print axioms LibAccB2Proj.tmplB
#print axioms LibAccB2Proj.tmplB_fill
#print axioms LibAccB2Proj.encB_fill
#print axioms LibAccB2Proj.Bd
#print axioms LibAccB2Proj.g3_bd
#print axioms LibAccB2Proj.allF_app
#print axioms LibAccB2Proj.steps_bd
#print axioms LibAccB2Proj.unit_bd
#print axioms LibAccB2Proj.ctr_bd
#print axioms LibAccB2Proj.wfB
#print axioms LibAccB2Proj.lang_iff
#print axioms LibAccB2Proj.b2_proj
