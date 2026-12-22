/-
  lib/acc/AccSig3RedOF.lean — T46 shared library, P vs NP cell 5' (round 51a): no reduction from Sig3Lang whose output
  bits are small formulas into a language with a small oracle formula. Each output bit j is an oracle formula σ j
  (fan-in ≤ W, depth ≤ D', at most c leaves); the target has an oracle formula g (fan-in ≤ W, depth ≤ D). Substituting
  σ j for the variable j of g (sb) keeps the value on the reduced input (ev_sb), gives fan-in ≤ W and depth ≤ D + D'
  (ok_sb), at most c·leaves(g) leaves (lv_sb) and root cost ≤ top g + W (top_sb). AccSig3OF.sig3_no_local_of then gives
      w·K·(K + 1) ≤ (W + 1)(D + D' + 1)·c·leaves(g) + (top g + W)·(K + 1)        (sig3_red_of)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3OF

namespace LibAccSig3RedOF
open Found.Pnp815 LibAccMagLocal LibAccNechED LibAccBinCnf LibAccSig3Bin LibAccNechOF LibAccMagDnf2

variable (σ : Nat → OF)

mutual
def sb : OF → OF
  | .var j => σ j
  | .neg f => .neg (sb f)
  | .andG l => .andG (sbL l)
  | .orG l => .orG (sbL l)
  | .modG m l => .modG m (sbL l)
  | .orc l => .orc (sbL l)
def sbL : OFL → OFL
  | .nil => .nil
  | .cons f l => .cons (sb f) (sbL l)
end

/-- the reduced input. -/
def yOf (O : List Bool → Bool) (x : Nat → Bool) (j : Nat) : Bool := evO O x (σ j)

mutual
theorem ev_sb (O : List Bool → Bool) (x : Nat → Bool) : ∀ g : OF, evO O x (sb σ g) = evO O (yOf σ O x) g
  | .var _ => rfl
  | .neg f => by show (!evO O x (sb σ f)) = (!evO O _ f); rw [ev_sb O x f]
  | .andG l => (ev_sbL O x l).1
  | .orG l => (ev_sbL O x l).2.1
  | .modG m l => by
    show (match cntO O x m (sbL σ l) with | 0 => false | _ + 1 => true) =
      (match cntO O _ m l with | 0 => false | _ + 1 => true)
    rw [(ev_sbL O x l).2.2.1 m]
  | .orc l => by show O (valO O x (sbL σ l)) = O (valO O _ l); rw [(ev_sbL O x l).2.2.2]
theorem ev_sbL (O : List Bool → Bool) (x : Nat → Bool) : ∀ l : OFL,
    allO O x (sbL σ l) = allO O (yOf σ O x) l ∧ anyO O x (sbL σ l) = anyO O (yOf σ O x) l ∧
    (∀ m, cntO O x m (sbL σ l) = cntO O (yOf σ O x) m l) ∧ valO O x (sbL σ l) = valO O (yOf σ O x) l
  | .nil => ⟨rfl, rfl, fun _ => rfl, rfl⟩
  | .cons f l =>
    have hf := ev_sb O x f
    have hl := ev_sbL O x l
    ⟨by show (evO O x (sb σ f) && allO O x (sbL σ l)) = (evO O _ f && allO O _ l); rw [hf, hl.1],
     by show (evO O x (sb σ f) || anyO O x (sbL σ l)) = (evO O _ f || anyO O _ l); rw [hf, hl.2.1],
     fun m => by
      show (match evO O x (sb σ f) with | true => wrapM m (cntO O x m (sbL σ l) + 1) | false => cntO O x m (sbL σ l)) =
        (match evO O _ f with | true => wrapM m (cntO O _ m l + 1) | false => cntO O _ m l)
      rw [hf, hl.2.2.1 m],
     by show evO O x (sb σ f) :: valO O x (sbL σ l) = evO O _ f :: valO O _ l; rw [hf, hl.2.2.2]⟩
end

theorem len_sbL : ∀ l : OFL, lenOL (sbL σ l) = lenOL l
  | .nil => rfl
  | .cons _ l => congrArg (· + 1) (len_sbL l)

theorem succ_add' (a b : Nat) : a + 1 + b = a + b + 1 := by lib_nat

mutual
theorem ok_mono (W : Nat) : ∀ (D k : Nat) (f : OF), okO W D f → okO W (D + k) f
  | _, _, .var _, _ => trivial
  | D, k, .neg f, h => ok_mono W D k f h
  | D' + 1, k, .andG l, h => by
    rw [succ_add']; exact ⟨h.1, okL_mono W D' k l h.2⟩
  | D' + 1, k, .orG l, h => by
    rw [succ_add']; exact ⟨h.1, okL_mono W D' k l h.2⟩
  | D' + 1, k, .modG _ l, h => by
    rw [succ_add']; exact ⟨h.1, okL_mono W D' k l h.2⟩
  | D' + 1, k, .orc l, h => by
    rw [succ_add']; exact ⟨h.1, okL_mono W D' k l h.2⟩
  | 0, _, .andG _, h => False.elim h
  | 0, _, .orG _, h => False.elim h
  | 0, _, .modG _ _, h => False.elim h
  | 0, _, .orc _, h => False.elim h
theorem okL_mono (W : Nat) : ∀ (D k : Nat) (l : OFL), okL W D l → okL W (D + k) l
  | _, _, .nil, _ => trivial
  | D, k, .cons f l, h => ⟨ok_mono W D k f h.1, okL_mono W D k l h.2⟩
end

section
variable (W D' : Nat) (hσ : ∀ j, okO W D' (σ j))
include hσ

set_option linter.unusedSectionVars false in
mutual
theorem ok_sb : ∀ (D : Nat) (g : OF), okO W D g → okO W (D + D') (sb σ g)
  | D, .var j, _ => (Nat.add_comm D' D) ▸ ok_mono W D' D (σ j) (hσ j)
  | D, .neg f, h => ok_sb D f h
  | D'' + 1, .andG l, h => by
    rw [succ_add']; exact ⟨(len_sbL σ l).symm ▸ h.1, ok_sbL D'' l h.2⟩
  | D'' + 1, .orG l, h => by
    rw [succ_add']; exact ⟨(len_sbL σ l).symm ▸ h.1, ok_sbL D'' l h.2⟩
  | D'' + 1, .modG _ l, h => by
    rw [succ_add']; exact ⟨(len_sbL σ l).symm ▸ h.1, ok_sbL D'' l h.2⟩
  | D'' + 1, .orc l, h => by
    rw [succ_add']; exact ⟨(len_sbL σ l).symm ▸ h.1, ok_sbL D'' l h.2⟩
  | 0, .andG _, h => False.elim h
  | 0, .orG _, h => False.elim h
  | 0, .modG _ _, h => False.elim h
  | 0, .orc _, h => False.elim h
theorem ok_sbL : ∀ (D : Nat) (l : OFL), okL W D l → okL W (D + D') (sbL σ l)
  | _, .nil, _ => trivial
  | D, .cons f l, h => ⟨ok_sb D f h.1, ok_sbL D l h.2⟩
end

end

section
variable (c : Nat) (hc : ∀ j, lvO (σ j) ≤ c)
include hc

set_option linter.unusedSectionVars false in
mutual
theorem lv_sb : ∀ g : OF, lvO (sb σ g) ≤ c * lvO g
  | .var j => by show lvO (σ j) ≤ c * 1; rw [Nat.mul_one]; exact hc j
  | .neg f => lv_sb f
  | .andG l => lv_sbL l
  | .orG l => lv_sbL l
  | .modG _ l => lv_sbL l
  | .orc l => lv_sbL l
theorem lv_sbL : ∀ l : OFL, lvOL (sbL σ l) ≤ c * lvOL l
  | .nil => Nat.zero_le _
  | .cons f l => by
    show lvO (sb σ f) + lvOL (sbL σ l) ≤ c * (lvO f + lvOL l)
    have e : c * (lvO f + lvOL l) = c * lvO f + c * lvOL l := by lib_nat
    rw [e]; exact Nat.add_le_add (lv_sb f) (lv_sbL l)
end

end

theorem top_ok (W : Nat) : ∀ (D : Nat) (f : OF), okO W D f → top f ≤ W + 1
  | _, .var _, _ => Nat.succ_le_succ (Nat.zero_le W)
  | D, .neg f, h => top_ok W D f h
  | _ + 1, .andG _, _ => Nat.succ_le_succ (Nat.zero_le W)
  | _ + 1, .orG _, _ => Nat.succ_le_succ (Nat.zero_le W)
  | _ + 1, .modG _ _, h => Nat.le_succ_of_le h.1
  | _ + 1, .orc _, h => Nat.le_succ_of_le h.1
  | 0, .andG _, h => False.elim h
  | 0, .orG _, h => False.elim h
  | 0, .modG _ _, h => False.elim h
  | 0, .orc _, h => False.elim h

theorem top_sb (W D' : Nat) (hσ : ∀ j, okO W D' (σ j)) : ∀ g : OF, top (sb σ g) ≤ top g + W
  | .var j => by
    show top (σ j) ≤ 1 + W
    rw [Nat.add_comm]; exact top_ok W D' (σ j) (hσ j)
  | .neg f => top_sb W D' hσ f
  | .andG _ => Nat.le_add_right _ _
  | .orG _ => Nat.le_add_right _ _
  | .modG _ l => by show lenOL (sbL σ l) ≤ lenOL l + W; rw [len_sbL]; exact Nat.le_add_right _ _
  | .orc l => by show lenOL (sbL σ l) ≤ lenOL l + W; rw [len_sbL]; exact Nat.le_add_right _ _

/-- **No reduction by small formulas from Sig3Lang into a language with a small oracle formula.** -/
theorem sig3_red_of (K w u W' : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u)
    (hW' : (K + 1) * (w + u) + 7 ≤ 2 ^ W') (L : List Bool → Bool)
    (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true)) (O : List Bool → Bool)
    (W D D' c : Nat) (hσ : ∀ j, okO W D' (σ j)) (hc : ∀ j, lvO (σ j) ≤ c)
    (g : OF) (hok : okO W D g) (Lt : (Nat → Bool) → Bool) (hg : ∀ y, evO O y g = Lt y)
    (hred : ∀ x, Lt (yOf σ O x) = L (rdF x (cst (hdr W') ++ tCnfB W' (tmplS K (w + u) ((K + 1) * (w + u)))).length)) :
    w * K * (K + 1) ≤ (W + 1) * (D + D' + 1) * (c * lvO g) + (top g + W) * (K + 1) := by
  have h := LibAccSig3OF.sig3_no_local_of K w u W' hw hu hW' L hL O (sb σ g) W (D + D')
    (ok_sb σ W D' hσ D g hok) (fun y => by rw [ev_sb, hg, hred])
  exact Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_left _ (lv_sb σ c hc g))
    (Nat.mul_le_mul_right _ (top_sb σ W D' hσ g)))

end LibAccSig3RedOF

#print axioms LibAccSig3RedOF.ev_sb
#print axioms LibAccSig3RedOF.ev_sbL
#print axioms LibAccSig3RedOF.len_sbL
#print axioms LibAccSig3RedOF.succ_add'
#print axioms LibAccSig3RedOF.ok_mono
#print axioms LibAccSig3RedOF.okL_mono
#print axioms LibAccSig3RedOF.ok_sb
#print axioms LibAccSig3RedOF.ok_sbL
#print axioms LibAccSig3RedOF.lv_sb
#print axioms LibAccSig3RedOF.lv_sbL
#print axioms LibAccSig3RedOF.top_ok
#print axioms LibAccSig3RedOF.top_sb
#print axioms LibAccSig3RedOF.sig3_red_of
