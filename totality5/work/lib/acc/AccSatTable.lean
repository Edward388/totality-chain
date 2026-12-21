/-
  lib/acc/AccSatTable.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C2): satisfiability of an
  ACC0 formula of found/Pnp815 decided by one table (the correctness half of Williams' ACC0-SAT algorithm). With the
  first k of k + n' variables absorbed into one OR (AccRestrict), the formula becomes a SYM gate F over an AND list L
  (AccSymModel); after dropping the ANDs that read a variable ≥ n' (prune; they are false at every point used), one
  insertion pass and one zeta pass (AccZetaTree) give a tree whose leaves are the AND counts at all 2^n' points, and
      sat_table   (∃ x false from k + n', evA x f = true) ↔ anyF F (zeta (insL L n')) = true,
  with |L| < 2^(A^Km), A = cC M M g · depth B, Km = 15 · 9^g + 6, g = (M·M + 1)(d + 3), for B at least the fan-in,
  2^k, n' + 1, M·M and (M·M + 1)(2^k (szA f + lvA f) + 2)/2. The table work is |L| · n' insertion steps,
  n' · 2^(n'−1) additions (zc_full) and 2^n' leaf reads.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRestrict
import lib.acc.AccZetaTree

namespace LibAccSatTable
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI
  LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort
  LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne
  LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField
  LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer
  LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict

/-- every variable of the term is below n. -/
def allLtB (n : Nat) : List Nat → Bool
  | [] => true
  | j :: ms => Nat.blt j n && allLtB n ms

/-- the terms whose variables are all below n. -/
def prune (n : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | ms :: L => match allLtB n ms with
    | true => ms :: prune n L
    | false => prune n L

theorem varsLt_of (n : Nat) : ∀ ms : List Nat, allLtB n ms = true → LibAccZetaTree.VarsLt n ms
  | [], _, _, h => nomatch h
  | i :: ms, h, j, hj => by
    have h' : (Nat.blt i n && allLtB n ms) = true := h
    have hj' : (Nat.beq j i || memB j ms) = true := hj
    cases hb : Nat.blt i n with
    | false => rw [hb] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hb] at h'
      cases hji : Nat.beq j i with
      | true => rw [LibAccMixedSeeds.eq_of_beq j i hji]; exact Nat.le_of_ble_eq_true hb
      | false => rw [hji] at hj'; exact varsLt_of n ms h' j hj'

theorem allVars_prune (n : Nat) : ∀ L, LibAccZetaTree.AllVarsLt n (prune n L)
  | [] => trivial
  | ms :: L => by
    show LibAccZetaTree.AllVarsLt n (match allLtB n ms with | true => ms :: prune n L | false => prune n L)
    cases h : allLtB n ms with
    | true => exact ⟨varsLt_of n ms h, allVars_prune n L⟩
    | false => exact allVars_prune n L

theorem allT_false (n : Nat) (x : Nat → Bool) (hx : ∀ i, n ≤ i → x i = false) :
    ∀ ms : List Nat, allLtB n ms = false → allT x ms = false
  | [], h => nomatch h
  | j :: ms, h => by
    show (x j && allT x ms) = false
    have h' : (Nat.blt j n && allLtB n ms) = false := h
    cases hb : Nat.blt j n with
    | false => rw [hx j (LibAccModelTr.ge_of_blt hb)]; rfl
    | true => rw [hb] at h'; rw [allT_false n x hx ms h']; cases x j <;> rfl

theorem cnt_prune (n : Nat) (x : Nat → Bool) (hx : ∀ i, n ≤ i → x i = false) :
    ∀ L, cntA x (prune n L) = cntA x L
  | [] => rfl
  | ms :: L => by
    show cntA x (match allLtB n ms with | true => ms :: prune n L | false => prune n L) =
      (match allT x ms with | true => 1 | false => 0) + cntA x L
    cases h : allLtB n ms with
    | true =>
      show (match allT x ms with | true => 1 | false => 0) + cntA x (prune n L) = _
      rw [cnt_prune n x hx L]
    | false =>
      rw [allT_false n x hx ms h, cnt_prune n x hx L]
      exact (Nat.zero_add _).symm

theorem len_prune (n : Nat) : ∀ L, lenL (prune n L) ≤ lenL L
  | [] => Nat.le_refl 0
  | ms :: L => by
    show lenL (match allLtB n ms with | true => ms :: prune n L | false => prune n L) ≤ lenL L + 1
    cases allLtB n ms with
    | true => exact Nat.succ_le_succ (len_prune n L)
    | false => exact Nat.le_trans (len_prune n L) (Nat.le_succ _)

/-- some leaf satisfies F. -/
def anyF (F : Nat → Bool) : LibAccZetaTree.BT → Bool
  | .leaf v => F v
  | .node a b => anyF F a || anyF F b

theorem varsFrom_congr (y y' : Nat → Bool) : ∀ k i, (∀ j, i ≤ j → j < i + k → y j = y' j) →
    varsFrom y i k = varsFrom y' i k
  | 0, _, _ => rfl
  | k + 1, i, h => by
    show y i :: varsFrom y (i + 1) k = y' i :: varsFrom y' (i + 1) k
    rw [h i (Nat.le_refl i) (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.succ_le_succ (Nat.le_add_right i k))),
      varsFrom_congr y y' k (i + 1) (fun j h1 h2 => h j (Nat.le_trans (Nat.le_succ i) h1)
        (Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (by lib_nat))))]

def upd (y : Nat → Bool) (i : Nat) (b : Bool) (j : Nat) : Bool :=
  match Nat.beq j i with
  | true => b
  | false => y j

theorem upd_other (y : Nat → Bool) (i : Nat) (b : Bool) (j : Nat) (h : i + 1 ≤ j) : upd y i b j = y j := by
  show (match Nat.beq j i with | true => b | false => y j) = y j
  cases e : Nat.beq j i with
  | false => rfl
  | true =>
    have e' := LibAccMixedSeeds.eq_of_beq j i e
    rw [e'] at h; exact absurd h (Nat.not_succ_le_self i)

theorem upd_self (y : Nat → Bool) (i : Nat) (b : Bool) : upd y i b i = b := by
  show (match Nat.beq i i with | true => b | false => y i) = b
  rw [LibAccMixedSeeds.beq_self]

theorem anyF_spec (F : Nat → Bool) : ∀ k (T : LibAccZetaTree.BT), LibAccZetaTree.Full k T → ∀ i,
    (anyF F T = true ↔ ∃ y : Nat → Bool, F (LibAccZetaTree.get T (varsFrom y i k)) = true)
  | 0, .leaf _, _, _ => ⟨fun h => ⟨fun _ => false, h⟩, fun ⟨_, h⟩ => h⟩
  | 0, .node _ _, h, _ => nomatch h
  | _ + 1, .leaf _, h, _ => nomatch h
  | k + 1, .node a b, ⟨ha, hb⟩, i => by
    have IA := anyF_spec F k a ha (i + 1)
    have IB := anyF_spec F k b hb (i + 1)
    constructor
    · intro h
      have h' : (anyF F a || anyF F b) = true := h
      cases e : anyF F a with
      | true =>
        obtain ⟨y, hy⟩ := IA.1 e
        refine ⟨upd y i false, ?_⟩
        show F (LibAccZetaTree.get (.node a b) (upd y i false i :: varsFrom (upd y i false) (i + 1) k)) = true
        rw [upd_self, varsFrom_congr _ y k (i + 1) (fun j h1 _ => upd_other y i false j h1)]
        exact hy
      | false =>
        rw [e] at h'
        obtain ⟨y, hy⟩ := IB.1 h'
        refine ⟨upd y i true, ?_⟩
        show F (LibAccZetaTree.get (.node a b) (upd y i true i :: varsFrom (upd y i true) (i + 1) k)) = true
        rw [upd_self, varsFrom_congr _ y k (i + 1) (fun j h1 _ => upd_other y i true j h1)]
        exact hy
    · intro ⟨y, hy⟩
      have hy' : F (LibAccZetaTree.get (.node a b) (y i :: varsFrom y (i + 1) k)) = true := hy
      cases e : y i with
      | false => rw [e] at hy'; exact or_true_l (IA.2 ⟨y, hy'⟩)
      | true => rw [e] at hy'; exact or_true_r (IB.2 ⟨y, hy'⟩)

/-- y cut to 0 … n−1. -/
def cut (y : Nat → Bool) (n : Nat) (j : Nat) : Bool :=
  match Nat.blt j n with
  | true => y j
  | false => false

theorem cut_false (y : Nat → Bool) (n : Nat) (j : Nat) (h : n ≤ j) : cut y n j = false := by
  show (match Nat.blt j n with | true => y j | false => false) = false
  cases e : Nat.blt j n with
  | false => rfl
  | true => exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true e) h) (Nat.not_succ_le_self j)

theorem cut_eq (y : Nat → Bool) (n : Nat) (j : Nat) (h : j < n) : cut y n j = y j := by
  show (match Nat.blt j n with | true => y j | false => false) = y j
  have e : Nat.blt j n = true := Nat.ble_eq_true_of_le h
  rw [e]

/-- **Satisfiability decided by one table.** -/
theorem sat_table (n' k M d B : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hfan : fanA f ≤ B) (h2k : 2 ^ k ≤ B) (hn : n' + 1 ≤ B) (hMB : M * M ≤ B)
    (hsz : (M * M + 1) * (2 ^ k * (szA f + lvA f) + 2) ≤ 2 * B) :
    ∃ L : List (List Nat), ∃ F : Nat → Bool,
      lenL L < 2 ^ ((cC M M ((M * M + 1) * (d + 2 + 1)) * depth B) ^ kKm ((M * M + 1) * (d + 2 + 1))) ∧
      LibAccZetaTree.AllVarsLt n' L ∧
      ((∃ x : Nat → Bool, (∀ i, k + n' ≤ i → x i = false) ∧ evA x f = true) ↔
        anyF F (LibAccZetaTree.zeta (LibAccZetaTree.insL L n')) = true) := by
  obtain ⟨hm1, hs1, hd1, hf1⟩ := orRest_shape k f M hmod
  have hsz' : (M * M + 1) * (szA (orRest k f) + 1) ≤ 2 * B :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hs1)) hsz
  obtain ⟨L, F, hev, _, hlen⟩ := acc_sym_model n' M (d + 2) B (orRest k f) hM hm1
    (Nat.le_trans hd1 (Nat.add_le_add_right hd 2)) (Nat.le_trans hf1 (max_le' h2k hfan)) hn hMB hsz'
  refine ⟨prune n' L, F, Nat.lt_of_le_of_lt (len_prune n' L) hlen, allVars_prune n' L, ?_⟩
  have hT := LibAccZetaTree.full_zeta n' _ (LibAccZetaTree.full_insL n' (prune n' L))
  refine (sat_orRest k n' f).trans ⟨fun ⟨y, hy, hf⟩ => ?_, fun h => ?_⟩
  · refine (anyF_spec F n' _ hT 0).2 ⟨y, ?_⟩
    rw [LibAccZetaTree.eval_all n' _ (allVars_prune n' L) y, cnt_prune n' y hy L, ← hev y hy]
    exact hf
  · obtain ⟨y, hy⟩ := (anyF_spec F n' _ hT 0).1 h
    refine ⟨cut y n', fun i hi => cut_false y n' i hi, ?_⟩
    have e1 : varsFrom y 0 n' = varsFrom (cut y n') 0 n' :=
      varsFrom_congr y _ n' 0 (fun j _ h2 => (cut_eq y n' j (Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (Nat.zero_add n')))).symm)
    rw [e1, LibAccZetaTree.eval_all n' _ (allVars_prune n' L) _, cnt_prune n' _ (fun i hi => cut_false y n' i hi) L] at hy
    rw [hev _ (fun i hi => cut_false y n' i hi)]
    exact hy

end LibAccSatTable

#print axioms LibAccSatTable.varsLt_of
#print axioms LibAccSatTable.allVars_prune
#print axioms LibAccSatTable.allT_false
#print axioms LibAccSatTable.cnt_prune
#print axioms LibAccSatTable.len_prune
#print axioms LibAccSatTable.varsFrom_congr
#print axioms LibAccSatTable.upd_other
#print axioms LibAccSatTable.upd_self
#print axioms LibAccSatTable.anyF_spec
#print axioms LibAccSatTable.cut_false
#print axioms LibAccSatTable.cut_eq
#print axioms LibAccSatTable.sat_table
