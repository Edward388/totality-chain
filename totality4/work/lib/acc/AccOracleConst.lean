/-
  lib/acc/AccOracleConst.lean — T46 shared library, P vs NP cell 5' (round 1434, route K4 of round 1432): with a
  constant oracle the oracle gates can be dropped. dropO b G replaces every oracle gate of G by the constant b
  (an empty AND or empty OR); the result is an ordinary ACC formula with the same value under the constant oracle,
  no more leaves and no more depth. So for O = (fun _ => b) the hypothesis KH O of window 5 (Pnp2443) is a
  statement about ordinary depth-bounded ACC formulas only.
    dropO, ev_drop        evA x (dropO b G) = evO (fun _ => b) x G
    lv_drop, dp_drop      lvA (dropO b G) <= lvO G,  dpA (dropO b G) <= dpO G
    LBA, lbd_const        a leaf bound for ACC formulas of depth <= d gives LBd (fun _ => b) P X d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKrwCondD
import lib.acc.AccRestrict
import lib.acc.AccEwAF4

namespace LibAccOracleConst
open Found.Pnp815 LibAccMagLocal LibAccMagDnf2 LibAccMagDeg LibAccKrwCondD LibAccRestrict

def cstB : Bool → AF
  | true => .andG .nil
  | false => .orG .nil

theorem ev_cstB (x : Nat → Bool) : ∀ b, evA x (cstB b) = b
  | true => rfl
  | false => rfl

mutual
def dropO (b : Bool) : OF → AF
  | .var i => .var i
  | .neg f => .neg (dropO b f)
  | .andG l => .andG (dropL b l)
  | .orG l => .orG (dropL b l)
  | .modG m l => .modG m (dropL b l)
  | .orc _ => cstB b
def dropL (b : Bool) : OFL → AFL
  | .nil => .nil
  | .cons f l => .cons (dropO b f) (dropL b l)
end

mutual
theorem ev_drop (b : Bool) (x : Nat → Bool) : ∀ G : OF, evA x (dropO b G) = evO (fun _ => b) x G
  | .var _ => rfl
  | .neg f => by show (!evA x (dropO b f)) = !evO (fun _ => b) x f; rw [ev_drop b x f]
  | .andG l => all_drop b x l
  | .orG l => any_drop b x l
  | .modG m l => by
    show (match cntM x m (dropL b l) with | 0 => false | _ + 1 => true) =
      (match cntO (fun _ => b) x m l with | 0 => false | _ + 1 => true)
    rw [cnt_drop b x m l]
  | .orc _ => ev_cstB x b
theorem all_drop (b : Bool) (x : Nat → Bool) : ∀ l : OFL, allA x (dropL b l) = allO (fun _ => b) x l
  | .nil => rfl
  | .cons f l => by
    show (evA x (dropO b f) && allA x (dropL b l)) = (evO (fun _ => b) x f && allO (fun _ => b) x l)
    rw [ev_drop b x f, all_drop b x l]
theorem any_drop (b : Bool) (x : Nat → Bool) : ∀ l : OFL, anyA x (dropL b l) = anyO (fun _ => b) x l
  | .nil => rfl
  | .cons f l => by
    show (evA x (dropO b f) || anyA x (dropL b l)) = (evO (fun _ => b) x f || anyO (fun _ => b) x l)
    rw [ev_drop b x f, any_drop b x l]
theorem cnt_drop (b : Bool) (x : Nat → Bool) (m : Nat) : ∀ l : OFL, cntM x m (dropL b l) = cntO (fun _ => b) x m l
  | .nil => rfl
  | .cons f l => by
    show (match evA x (dropO b f) with | true => wrapM m (cntM x m (dropL b l) + 1) | false => cntM x m (dropL b l)) =
      (match evO (fun _ => b) x f with | true => wrapM m (cntO (fun _ => b) x m l + 1) | false => cntO (fun _ => b) x m l)
    rw [ev_drop b x f, cnt_drop b x m l]
end

theorem lv_cstB : ∀ b, lvA (cstB b) = 0
  | true => rfl
  | false => rfl

mutual
theorem lv_drop (b : Bool) : ∀ G : OF, lvA (dropO b G) ≤ lvO G
  | .var _ => Nat.le_refl 1
  | .neg f => lv_drop b f
  | .andG l => lvL_drop b l
  | .orG l => lvL_drop b l
  | .modG _ l => lvL_drop b l
  | .orc _ => by show lvA (cstB b) ≤ _; rw [lv_cstB]; exact Nat.zero_le _
theorem lvL_drop (b : Bool) : ∀ l : OFL, lvL (dropL b l) ≤ lvOL l
  | .nil => Nat.le_refl 0
  | .cons f l => Nat.add_le_add (lv_drop b f) (lvL_drop b l)
end

theorem dp_cstB : ∀ b, dpA (cstB b) = 1
  | true => rfl
  | false => rfl

mutual
theorem dp_drop (b : Bool) : ∀ G : OF, dpA (dropO b G) ≤ dpO G
  | .var _ => Nat.le_refl 0
  | .neg f => dp_drop b f
  | .andG l => Nat.succ_le_succ (dpL_drop b l)
  | .orG l => Nat.succ_le_succ (dpL_drop b l)
  | .modG _ l => Nat.succ_le_succ (dpL_drop b l)
  | .orc l => by show dpA (cstB b) ≤ dpOL l + 1; rw [dp_cstB]; exact Nat.succ_le_succ (Nat.zero_le _)
theorem dpL_drop (b : Bool) : ∀ l : OFL, dpL (dropL b l) ≤ dpOL l
  | .nil => Nat.le_refl 0
  | .cons f l => LibAccEwAF4.max_le _ _ _
      (Nat.le_trans (dp_drop b f) (LibAccToLC.max_le_l _ _))
      (Nat.le_trans (dpL_drop b l) (LibAccToLC.max_le_r _ _))
end

/-- every ordinary ACC formula of depth at most d computing P has at least X leaves. -/
def LBA (P : (Nat → Bool) → Bool) (X d : Nat) : Prop :=
  ∀ f : AF, dpA f ≤ d → (∀ x, evA x f = P x) → X ≤ lvA f

/-- **constant oracle**: an ACC leaf bound is an oracle-formula leaf bound for the constant oracle. -/
theorem lbd_const (b : Bool) (P : (Nat → Bool) → Bool) (X d : Nat) (h : LBA P X d) : LBd (fun _ => b) P X d :=
  fun G hd hG => Nat.le_trans
    (h (dropO b G) (Nat.le_trans (dp_drop b G) hd) (fun x => (ev_drop b x G).trans (hG x)))
    (lv_drop b G)

end LibAccOracleConst

#print axioms LibAccOracleConst.ev_cstB
#print axioms LibAccOracleConst.ev_drop
#print axioms LibAccOracleConst.all_drop
#print axioms LibAccOracleConst.any_drop
#print axioms LibAccOracleConst.cnt_drop
#print axioms LibAccOracleConst.lv_cstB
#print axioms LibAccOracleConst.lv_drop
#print axioms LibAccOracleConst.lvL_drop
#print axioms LibAccOracleConst.dp_cstB
#print axioms LibAccOracleConst.dp_drop
#print axioms LibAccOracleConst.dpL_drop
#print axioms LibAccOracleConst.lbd_const
