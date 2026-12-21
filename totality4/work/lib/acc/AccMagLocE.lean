/-
  lib/acc/AccMagLocE.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, path 1 in window E): when an ACC0
  lower bound (the form of the Williams bound: depth d, modulus ≤ M, size and leaves bounded) localizes.
  The ACC0 class carried over to the oracle formulas OV of AccMagFix (dpV, lvV, ModV; an oracle gate counts as a
  constant leaf-free gate of depth 1, which is what elim turns it into).
    agree_patch     patch ps z x agrees with z on ps
    dp_elim, lv_elim, mod_elim, ev/sz from AccMagFix   elim keeps the ACC0 class
    LBfixA, LBlocVA ACC0 versions of LBfix and LBlocV
    loc_of_fixA     LBfixA L s lv d M w → LBlocVA L s lv d M w
    ClosedHard      every restriction of L that fixes ≤ w positions is hard for ACC0 one size class up
                    (size s + lv, depth d + 1, modulus ≤ M)  — the restriction-closed form of a lower bound
    fix_of_closed   ClosedHard → LBfixA
    loc_E           ClosedHard → LBlocVA        (a restriction-closed ACC0 lower bound localizes to w oracle wires)
    UpLocVA, barrier_E   a local upper bound with ≤ w oracle wires (window E) refutes ClosedHard
  So path 1 in window E is blocked exactly for lower bounds of the ClosedHard form; the Williams bound escapes only
  if its target is not restriction-closed at w = (log n)^(O(C)) fixed positions.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagFix
import lib.acc.AccMagRestr

namespace LibAccMagLocE
open Found.Pnp815 LibAccMagLocal LibAccMagFix LibAccMagRestr LibAccModelTr LibAccCompose

/-- the positions qs all lie in ps. -/
def SubN (qs ps : List Nat) : Prop := ∀ i, memN i qs = true → memN i ps = true

theorem beq_self : ∀ i : Nat, Nat.beq i i = true
  | 0 => rfl
  | i + 1 => beq_self i

theorem agree_sub (ps : List Nat) (z x : Nat → Bool) : ∀ qs, SubN qs ps → agreeOn (patch ps z x) z qs
  | [], _ => True.intro
  | i :: qs, h => by
    have hi : memN i ps = true := h i (by show (Nat.beq i i || memN i qs) = true; rw [beq_self]; rfl)
    refine ⟨?_, agree_sub ps z x qs (fun j hj => h j ?_)⟩
    · show cond (memN i ps) (z i) (x i) = z i
      rw [hi]; rfl
    · show (Nat.beq j i || memN j qs) = true
      rw [hj]; cases Nat.beq j i <;> rfl

/-- **patch ps z x agrees with z on ps.** -/
theorem agree_patch (ps : List Nat) (z x : Nat → Bool) : agreeOn (patch ps z x) z ps :=
  agree_sub ps z x ps (fun _ h => h)

mutual
def dpV : OV → Nat
  | .var _ => 0
  | .neg f => dpV f
  | .andG l => dpVL l + 1
  | .orG l => dpVL l + 1
  | .modG _ l => dpVL l + 1
  | .orcV _ => 1
def dpVL : OVL → Nat
  | .nil => 0
  | .cons f l => Nat.max (dpV f) (dpVL l)
end

mutual
def lvV : OV → Nat
  | .var _ => 1
  | .neg f => lvV f
  | .andG l => lvVL l
  | .orG l => lvVL l
  | .modG _ l => lvVL l
  | .orcV _ => 0
def lvVL : OVL → Nat
  | .nil => 0
  | .cons f l => lvV f + lvVL l
end

mutual
def ModV (M : Nat) : OV → Prop
  | .var _ => True
  | .neg f => ModV M f
  | .andG l => ModVL M l
  | .orG l => ModVL M l
  | .modG m l => m ≤ M ∧ ModVL M l
  | .orcV _ => True
def ModVL (M : Nat) : OVL → Prop
  | .nil => True
  | .cons f l => ModV M f ∧ ModVL M l
end

mutual
theorem dp_elim (O : List Bool → Bool) (z : Nat → Bool) : ∀ g : OV, dpA (elim O z g) = dpV g
  | .var _ => rfl
  | .neg f => dp_elim O z f
  | .andG l => congrArg (· + 1) (dpL_elim O z l)
  | .orG l => congrArg (· + 1) (dpL_elim O z l)
  | .modG _ l => congrArg (· + 1) (dpL_elim O z l)
  | .orcV is => by
    show dpA (cond (O (is.map z)) (.andG .nil) (.orG .nil)) = 1
    cases O (is.map z) <;> rfl
theorem dpL_elim (O : List Bool → Bool) (z : Nat → Bool) : ∀ l : OVL, dpL (elimL O z l) = dpVL l
  | .nil => rfl
  | .cons f l => by
    show Nat.max (dpA (elim O z f)) (dpL (elimL O z l)) = Nat.max (dpV f) (dpVL l)
    rw [dp_elim O z f, dpL_elim O z l]
end

mutual
theorem lv_elim (O : List Bool → Bool) (z : Nat → Bool) : ∀ g : OV, lvA (elim O z g) = lvV g
  | .var _ => rfl
  | .neg f => lv_elim O z f
  | .andG l => lvL_elim O z l
  | .orG l => lvL_elim O z l
  | .modG _ l => lvL_elim O z l
  | .orcV is => by
    show lvA (cond (O (is.map z)) (.andG .nil) (.orG .nil)) = 0
    cases O (is.map z) <;> rfl
theorem lvL_elim (O : List Bool → Bool) (z : Nat → Bool) : ∀ l : OVL, LibAccCompose.lvL (elimL O z l) = lvVL l
  | .nil => rfl
  | .cons f l => by
    show lvA (elim O z f) + LibAccCompose.lvL (elimL O z l) = lvV f + lvVL l
    rw [lv_elim O z f, lvL_elim O z l]
end

mutual
theorem mod_elim (M : Nat) (O : List Bool → Bool) (z : Nat → Bool) : ∀ g : OV, ModV M g → ModLe M (elim O z g)
  | .var _, _ => True.intro
  | .neg f, h => mod_elim M O z f h
  | .andG l, h => modL_elim M O z l h
  | .orG l, h => modL_elim M O z l h
  | .modG _ l, h => ⟨h.1, modL_elim M O z l h.2⟩
  | .orcV is, _ => by
    show ModLe M (cond (O (is.map z)) (.andG .nil) (.orG .nil))
    cases O (is.map z) <;> exact True.intro
theorem modL_elim (M : Nat) (O : List Bool → Bool) (z : Nat → Bool) : ∀ l : OVL, ModVL M l → ModLeL M (elimL O z l)
  | .nil, _ => True.intro
  | .cons f l, h => ⟨mod_elim M O z f h.1, modL_elim M O z l h.2⟩
end

/-- an ACC0 lower bound that survives fixing w positions. -/
def LBfixA (L : (Nat → Bool) → Bool) (s lv d M w : Nat) : Prop :=
  ∀ ps : List Nat, ps.length ≤ w → ∀ z : Nat → Bool, ∀ f : AF, szA f ≤ s → lvA f ≤ lv → dpA f ≤ d → ModLe M f →
    ∃ x, agreeOn x z ps ∧ evA x f ≠ L x

/-- no ACC0 oracle formula with ≤ w oracle wires computes L, for any oracle. -/
def LBlocVA (L : (Nat → Bool) → Bool) (s lv d M w : Nat) : Prop :=
  ∀ O : List Bool → Bool, ∀ g : OV, szV g ≤ s → lvV g ≤ lv → dpV g ≤ d → ModV M g → wiV g ≤ w →
    ∃ x, evV O x g ≠ L x

/-- **An ACC0 lower bound that survives fixing localizes.** -/
theorem loc_of_fixA (L : (Nat → Bool) → Bool) (s lv d M w : Nat) (h : LBfixA L s lv d M w) : LBlocVA L s lv d M w :=
  fun O g hs hl hd hm hw =>
    match h (oV g) hw (fun _ => false) (elim O (fun _ => false) g) (by rw [sz_elim]; exact hs)
        (by rw [lv_elim O (fun _ => false) g]; exact hl) (by rw [dp_elim O (fun _ => false) g]; exact hd) (mod_elim M O _ g hm) with
    | ⟨x, hx, hne⟩ => ⟨x, fun e => hne ((ev_elim O x _ g hx).trans e)⟩

/-- every restriction of L fixing ≤ w positions is hard for ACC0 one size class up. -/
def ClosedHard (L : (Nat → Bool) → Bool) (s lv d M w : Nat) : Prop :=
  ∀ ps : List Nat, ps.length ≤ w → ∀ z : Nat → Bool, ∀ f : AF, szA f ≤ s + lv → dpA f ≤ d + 1 → ModLe M f →
    ∃ x, evA x f ≠ L (patch ps z x)

theorem fix_of_closed (L : (Nat → Bool) → Bool) (s lv d M w : Nat) (h : ClosedHard L s lv d M w) :
    LBfixA L s lv d M w := fun ps hp z f hs hl hd hm =>
  match lb_of_restr (fun x => L (patch ps z x)) s lv d M (h ps hp z) ps z L (fun _ => rfl) f hs hl hd hm with
  | ⟨x, hx⟩ => ⟨patch ps z x, agree_patch ps z x, hx⟩

/-- **A restriction-closed ACC0 lower bound localizes (window E).** -/
theorem loc_E (L : (Nat → Bool) → Bool) (s lv d M w : Nat) (h : ClosedHard L s lv d M w) : LBlocVA L s lv d M w :=
  loc_of_fixA L s lv d M w (fix_of_closed L s lv d M w h)

/-- a local ACC0 upper bound with ≤ w oracle wires. -/
def UpLocVA (L : (Nat → Bool) → Bool) (s lv d M w : Nat) : Prop :=
  ∃ O : List Bool → Bool, ∃ g : OV, szV g ≤ s ∧ lvV g ≤ lv ∧ dpV g ≤ d ∧ ModV M g ∧ wiV g ≤ w ∧ ∀ x, evV O x g = L x

/-- **Window E barrier for restriction-closed bounds.** -/
theorem barrier_E (L : (Nat → Bool) → Bool) (s lv d M w : Nat) (hU : UpLocVA L s lv d M w) :
    ¬ ClosedHard L s lv d M w := fun hC =>
  match hU with
  | ⟨O, g, h1, h2, h3, h4, h5, h6⟩ => match loc_E L s lv d M w hC O g h1 h2 h3 h4 h5 with
    | ⟨x, hx⟩ => hx (h6 x)

end LibAccMagLocE

#print axioms LibAccMagLocE.beq_self
#print axioms LibAccMagLocE.agree_sub
#print axioms LibAccMagLocE.agree_patch
#print axioms LibAccMagLocE.dp_elim
#print axioms LibAccMagLocE.dpL_elim
#print axioms LibAccMagLocE.lv_elim
#print axioms LibAccMagLocE.lvL_elim
#print axioms LibAccMagLocE.mod_elim
#print axioms LibAccMagLocE.modL_elim
#print axioms LibAccMagLocE.loc_of_fixA
#print axioms LibAccMagLocE.fix_of_closed
#print axioms LibAccMagLocE.loc_E
#print axioms LibAccMagLocE.barrier_E
