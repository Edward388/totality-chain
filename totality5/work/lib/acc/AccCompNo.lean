/-
  lib/acc/AccCompNo.lean — T46 shared library, P vs NP cell 5' (round 9, compression route of work/PNP_MAG.md): W5 on the
  source side rules out compressions of element distinctness. A reduction with output formulas σ 0, …, σ (l−1) (ACC0
  formulas) followed by any G reading those l bits is an oracle formula with one oracle gate of fan-in l (toOF, mkL).
    ev_to       the embedding AF → OF keeps values
    lenD_to     the block description length of an embedded formula is at most 2·nodes
    comp_no     if G (σ-outputs) = ED on (K+1) blocks of w+u bits, then for every block i ≤ K
                  w·K ≤ l + Σ_{t < l, σ t depends on block i} 2·nodes(σ t)
  Summed over the K+1 blocks (by hand, not in this file): w·K·(K+1) ≤ (K+1)·l + 2·Σ_t nodes(σ t)·leaves(σ t); so either l ≥ w·K/2 (no compression)
  or the output formulas already have about n² size (no amplification in AccCompAmp.comp_amp).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCompAmp
import lib.acc.AccCompose

namespace LibAccCompNo
open Found.Pnp815 LibAccMagLocal LibAccMagNechOracle LibAccNechCount LibAccNechED LibAccNechSep

mutual
def toOF : AF → OF
  | .var i => .var i
  | .neg f => .neg (toOF f)
  | .andG l => .andG (toL l)
  | .orG l => .orG (toL l)
  | .modG m l => .modG m (toL l)
def toL : AFL → OFL
  | .nil => .nil
  | .cons f l => .cons (toOF f) (toL l)
end

mutual
theorem ev_to (O : List Bool → Bool) (x : Nat → Bool) : ∀ f : AF, evO O x (toOF f) = evA x f
  | .var _ => rfl
  | .neg f => by show (!evO O x (toOF f)) = !evA x f; rw [ev_to O x f]
  | .andG l => all_to O x l
  | .orG l => any_to O x l
  | .modG m l => by
    show (match cntO O x m (toL l) with | 0 => false | _ + 1 => true) = (match cntM x m l with | 0 => false | _ + 1 => true)
    rw [cnt_to O x m l]
theorem all_to (O : List Bool → Bool) (x : Nat → Bool) : ∀ l : AFL, allO O x (toL l) = allA x l
  | .nil => rfl
  | .cons f l => by show (evO O x (toOF f) && allO O x (toL l)) = (evA x f && allA x l); rw [ev_to O x f, all_to O x l]
theorem any_to (O : List Bool → Bool) (x : Nat → Bool) : ∀ l : AFL, anyO O x (toL l) = anyA x l
  | .nil => rfl
  | .cons f l => by show (evO O x (toOF f) || anyO O x (toL l)) = (evA x f || anyA x l); rw [ev_to O x f, any_to O x l]
theorem cnt_to (O : List Bool → Bool) (x : Nat → Bool) (m : Nat) : ∀ l : AFL, cntO O x m (toL l) = cntM x m l
  | .nil => rfl
  | .cons f l => by
    show (match evO O x (toOF f) with | true => wrapM m (cntO O x m (toL l) + 1) | false => cntO O x m (toL l)) =
      (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l)
    rw [ev_to O x f, cnt_to O x m l]
end

theorem two_mul_succ (a : Nat) : 2 * (a + 1) = 2 * a + 2 := by lib_nat

mutual
theorem lenD_to (inB : Nat → Bool) : ∀ f : AF, lenD inB (toOF f) ≤ 2 * ndA f
  | .var i => by
    show (match inB i with | true => 0 | false => 1) ≤ 2 * 1
    cases inB i <;> decide
  | .neg f => Nat.le_trans (lenD_to inB f) (Nat.mul_le_mul_left 2 (Nat.le_succ _))
  | .andG l => by
    show lenDL inB (toL l) + 1 ≤ 2 * (ndL l + 1)
    rw [two_mul_succ]
    exact Nat.add_le_add (Nat.le_trans (Nat.le_add_left _ _) (lenDL_to inB l)) (by decide)
  | .orG l => by
    show lenDL inB (toL l) + 1 ≤ 2 * (ndL l + 1)
    rw [two_mul_succ]
    exact Nat.add_le_add (Nat.le_trans (Nat.le_add_left _ _) (lenDL_to inB l)) (by decide)
  | .modG _ l => by
    show nFree inB (toL l) + lenDL inB (toL l) ≤ 2 * (ndL l + 1)
    exact Nat.le_trans (lenDL_to inB l) (Nat.mul_le_mul_left 2 (Nat.le_succ _))
theorem lenDL_to (inB : Nat → Bool) : ∀ l : AFL, nFree inB (toL l) + lenDL inB (toL l) ≤ 2 * ndL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    have ih := lenDL_to inB l
    have hf := lenD_to inB f
    have h1 := one_le_ndA f
    show nFree inB (.cons (toOF f) (toL l)) + lenDL inB (.cons (toOF f) (toL l)) ≤ 2 * (ndA f + ndL l)
    have e : 2 * (ndA f + ndL l) = 2 * ndA f + 2 * ndL l := by lib_nat
    rw [e]
    cases h : dep inB (toOF f) with
    | true =>
      show (match dep inB (toOF f) with | true => nFree inB (toL l) | false => nFree inB (toL l) + 1) +
        (match dep inB (toOF f) with | true => lenD inB (toOF f) + lenDL inB (toL l) | false => lenDL inB (toL l)) ≤ _
      rw [h]
      show nFree inB (toL l) + (lenD inB (toOF f) + lenDL inB (toL l)) ≤ _
      have e2 : nFree inB (toL l) + (lenD inB (toOF f) + lenDL inB (toL l)) =
          lenD inB (toOF f) + (nFree inB (toL l) + lenDL inB (toL l)) := by
        generalize nFree inB (toL l) = a; generalize lenD inB (toOF f) = b; generalize lenDL inB (toL l) = c; lib_nat
      rw [e2]; exact Nat.add_le_add hf ih
    | false =>
      show (match dep inB (toOF f) with | true => nFree inB (toL l) | false => nFree inB (toL l) + 1) +
        (match dep inB (toOF f) with | true => lenD inB (toOF f) + lenDL inB (toL l) | false => lenDL inB (toL l)) ≤ _
      rw [h]
      show nFree inB (toL l) + 1 + lenDL inB (toL l) ≤ _
      have e2 : nFree inB (toL l) + 1 + lenDL inB (toL l) = 1 + (nFree inB (toL l) + lenDL inB (toL l)) := by
        generalize nFree inB (toL l) = a; generalize lenDL inB (toL l) = c; lib_nat
      rw [e2]
      exact Nat.add_le_add (Nat.le_trans h1 (Nat.le_mul_of_pos_left (ndA f) (by decide))) ih
end

def mkL (f : Nat → OF) : Nat → OFL
  | 0 => .nil
  | n + 1 => .cons (f 0) (mkL (fun t => f (t + 1)) n)

def sH (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f 0 + sH (fun t => f (t + 1)) n

theorem val_mk (O : List Bool → Bool) (x : Nat → Bool) : ∀ n (f : Nat → OF),
    valO O x (mkL f n) = rdF (fun t => evO O x (f t)) n
  | 0, _ => rfl
  | n + 1, f => by
    show evO O x (f 0) :: valO O x (mkL (fun t => f (t + 1)) n) = evO O x (f 0) :: rdF (fun t => evO O x (f (t + 1))) n
    rw [val_mk O x n]

/-- per-block cost: free children count at most n, dependent ones cost 2·nodes. -/
theorem lenD_mk (inB : Nat → Bool) : ∀ n (σ : Nat → AF),
    nFree inB (mkL (fun t => toOF (σ t)) n) + lenDL inB (mkL (fun t => toOF (σ t)) n) ≤
      n + sH (fun t => cond (dep inB (toOF (σ t))) (2 * ndA (σ t)) 0) n
  | 0, _ => Nat.le_refl 0
  | n + 1, σ => by
    have ih := lenD_mk inB n (fun t => σ (t + 1))
    have hf := lenD_to inB (σ 0)
    show (match dep inB (toOF (σ 0)) with | true => nFree inB (mkL (fun t => toOF (σ (t + 1))) n) | false => nFree inB (mkL (fun t => toOF (σ (t + 1))) n) + 1) +
      (match dep inB (toOF (σ 0)) with | true => lenD inB (toOF (σ 0)) + lenDL inB (mkL (fun t => toOF (σ (t + 1))) n) | false => lenDL inB (mkL (fun t => toOF (σ (t + 1))) n)) ≤
      n + 1 + (cond (dep inB (toOF (σ 0))) (2 * ndA (σ 0)) 0 + sH (fun t => cond (dep inB (toOF (σ (t + 1)))) (2 * ndA (σ (t + 1))) 0) n)
    generalize nFree inB (mkL (fun t => toOF (σ (t + 1))) n) = a at ih ⊢
    generalize lenDL inB (mkL (fun t => toOF (σ (t + 1))) n) = b at ih ⊢
    generalize sH (fun t => cond (dep inB (toOF (σ (t + 1)))) (2 * ndA (σ (t + 1))) 0) n = c at ih ⊢
    cases dep inB (toOF (σ 0)) with
    | true =>
      show a + (lenD inB (toOF (σ 0)) + b) ≤ n + 1 + (2 * ndA (σ 0) + c)
      generalize lenD inB (toOF (σ 0)) = d at hf ⊢
      generalize 2 * ndA (σ 0) = e at hf ⊢
      have e1 : a + (d + b) = d + (a + b) := by lib_nat
      have e2 : n + 1 + (e + c) = e + (n + c) + 1 := by lib_nat
      rw [e1, e2]; exact Nat.le_succ_of_le (Nat.add_le_add hf ih)
    | false =>
      show a + 1 + b ≤ n + 1 + (0 + c)
      have e1 : a + 1 + b = (a + b) + 1 := by lib_nat
      have e2 : n + 1 + (0 + c) = (n + c) + 1 := by lib_nat
      rw [e1, e2]; exact Nat.succ_le_succ ih

theorem exp_le (x y : Nat) (h : 2 ^ x ≤ 2 ^ y) : x ≤ y := LibAccSig3Exp.exp_le x y h

/-- **No compression of ED** (per block). -/
theorem comp_no (K w u i : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (hi : i < K + 1)
    (l : Nat) (σ : Nat → AF) (G : (Nat → Bool) → Bool) (hG : ∀ y y', (∀ p, p < l → y p = y' p) → G y = G y')
    (hF : ∀ x, G (fun t => evA x (σ t)) = edB K (w + u) x) :
    w * K ≤ l + sH (fun t => cond (dep (inBi (w + u) i) (toOF (σ t))) (2 * ndA (σ t)) 0) l := by
  let inB := inBi (w + u) i
  let O : List Bool → Bool := fun v => G (fun t => getB v t)
  let gf : OF := .orc (mkL (fun t => toOF (σ t)) l)
  have hev : ∀ x, evO O x gf = G (fun t => evA x (σ t)) := fun x => by
    show G (fun t => getB (valO O x (mkL (fun t => toOF (σ t)) l)) t) = _
    rw [val_mk]
    exact hG _ _ (fun p hp => by rw [get_rdF l _ p hp, ev_to])
  let F : (Nat → Bool) → Bool := fun x => G (fun t => evA x (σ t))
  have hmix : ∀ y z, F (LibAccMagNechOracle.mix inB y z) = edB K (w + u) (LibAccNechAF.mix inB y z) := fun y z => by
    rw [← hF]
    show G (fun t => evA (LibAccMagNechOracle.mix inB y z) (σ t)) = G (fun t => evA (LibAccNechAF.mix inB y z) (σ t))
    exact hG _ _ (fun p _ => LibAccCompose.ev_congr _ _ (fun j => by
      show (match inB j with | true => y j | false => z j) = cond (inB j) (y j) (z j)
      cases inB j <;> rfl) (σ p))
  have hp := pw_map (fun a b : List Bool => a ≠ b ∧ a.length = w * K ∧ b.length = w * K)
    (LibAccW5.SubO inB F)
    (zOf w u i) (fun a b h => match sub_diff K w u i hw hu hi a b h.2.1 h.2.2 h.1 with
      | ⟨y, hy⟩ => ⟨y, by rw [hmix, hmix]; exact hy⟩) (allB (w * K))
    (pw_imp _ _ _ (fun a b ha hb h => ⟨h, allB_len _ a ha, allB_len _ b hb⟩) (pw_allB (w * K)))
  have hc := LibAccW5.w5_block inB O gf F hev _ hp
  rw [len_map, len_allB] at hc
  have h2 := exp_le _ _ hc
  refine Nat.le_trans h2 (Nat.le_trans ?_ (lenD_mk inB l σ))
  exact Nat.le_refl _

end LibAccCompNo

#print axioms LibAccCompNo.ev_to
#print axioms LibAccCompNo.all_to
#print axioms LibAccCompNo.any_to
#print axioms LibAccCompNo.cnt_to
#print axioms LibAccCompNo.two_mul_succ
#print axioms LibAccCompNo.lenD_to
#print axioms LibAccCompNo.lenDL_to
#print axioms LibAccCompNo.val_mk
#print axioms LibAccCompNo.lenD_mk
#print axioms LibAccCompNo.exp_le
#print axioms LibAccCompNo.comp_no
