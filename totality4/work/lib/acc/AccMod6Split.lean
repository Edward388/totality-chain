/-
  lib/acc/AccMod6Split.lean — T46 shared library, P vs NP cell 5' (round 280, W37 tool (a): two-prime coupling, first
  step). Designed to avoid W33 (no symmetric representation) and B1/B3 of AccW37Break (never computes in Z_6): every
  MOD_6 gate is replaced by OR(MOD_2, MOD_3) over the same (recursively split) children (sp6), which keeps the value
  (ev_sp6; nz6: n ≢ 0 mod 6 iff n ≢ 0 mod 2 or n ≢ 0 mod 3) and leaves no MOD_6 gate (no6_sp6). After the split
  every MOD gate has a prime modulus, and the remaining obstacle is exactly B6/W38: a single prime-field
  approximation must handle the gates of the other prime.
    nz6, ev_mod6, sp6, sp6L, cnt_sp6, ev_sp6, No6, No6L, no6_sp6
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod9
import lib.acc.AccW37Break

namespace LibAccMod6Split
open Found.Pnp815 LibMod LibAccMod9 LibAccW37Break

/-- **n ≢ 0 (mod 6) iff n ≢ 0 (mod 2) or n ≢ 0 (mod 3).** -/
theorem nz6 (n : Nat) : nzN (md 6 n) = (nzN (md 2 n) || nzN (md 3 n)) := by
  rw [md2_6 n, md3_6 n]
  have h := md_lt (by decide : 0 < 6) n
  generalize md 6 n = s at h
  match s, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | s + 6, h => exact absurd (Nat.le_of_succ_le_succ (Nat.le_trans h (Nat.le_add_left 6 s))) (Nat.not_succ_le_self (s + 5))

theorem ev_mod (x : Nat → Bool) (m : Nat) (hm : 0 < m) (l : AFL) : evA x (.modG m l) = nzN (md m (cntN x l)) := by
  show (match cntM x m l with | 0 => false | _ + 1 => true) = _
  rw [cntM_md x m hm l]
  generalize md m (cntN x l) = c
  cases c <;> rfl

/-- a MOD_6 gate equals OR(MOD_2, MOD_3) over the same children. -/
theorem ev_mod6 (x : Nat → Bool) (l : AFL) :
    evA x (.modG 6 l) = evA x (.orG (.cons (.modG 2 l) (.cons (.modG 3 l) .nil))) := by
  show _ = (evA x (.modG 2 l) || (evA x (.modG 3 l) || false))
  rw [ev_mod x 6 (by decide) l, ev_mod x 2 (by decide) l, ev_mod x 3 (by decide) l, nz6, Bool.or_false]

mutual
def sp6 : AF → AF
  | .var i => .var i
  | .neg f => .neg (sp6 f)
  | .andG l => .andG (sp6L l)
  | .orG l => .orG (sp6L l)
  | .modG m l => cond (Nat.beq m 6) (.orG (.cons (.modG 2 (sp6L l)) (.cons (.modG 3 (sp6L l)) .nil)))
      (.modG m (sp6L l))
def sp6L : AFL → AFL
  | .nil => .nil
  | .cons f l => .cons (sp6 f) (sp6L l)
end

mutual
theorem ev_sp6 (x : Nat → Bool) : ∀ f : AF, evA x (sp6 f) = evA x f
  | .var _ => rfl
  | .neg f => congrArg (fun b => !b) (ev_sp6 x f)
  | .andG l => all_sp6 x l
  | .orG l => any_sp6 x l
  | .modG m l => by
    unfold sp6
    match h : Nat.beq m 6 with
    | true =>
      have e : m = 6 := beq_true h
      subst e
      show _ = evA x (.modG 6 l)
      rw [ev_mod6]
      show (evA x (.modG 2 (sp6L l)) || (evA x (.modG 3 (sp6L l)) || false)) =
        (evA x (.modG 2 l) || (evA x (.modG 3 l) || false))
      show ((match cntM x 2 (sp6L l) with | 0 => false | _ + 1 => true) ||
        ((match cntM x 3 (sp6L l) with | 0 => false | _ + 1 => true) || false)) = _
      rw [cnt_sp6 x 2 l, cnt_sp6 x 3 l]; rfl
    | false =>
      show (match cntM x m (sp6L l) with | 0 => false | _ + 1 => true) =
        (match cntM x m l with | 0 => false | _ + 1 => true)
      rw [cnt_sp6 x m l]
theorem all_sp6 (x : Nat → Bool) : ∀ l : AFL, allA x (sp6L l) = allA x l
  | .nil => rfl
  | .cons f l => by
    show (evA x (sp6 f) && allA x (sp6L l)) = (evA x f && allA x l)
    rw [ev_sp6 x f, all_sp6 x l]
theorem any_sp6 (x : Nat → Bool) : ∀ l : AFL, anyA x (sp6L l) = anyA x l
  | .nil => rfl
  | .cons f l => by
    show (evA x (sp6 f) || anyA x (sp6L l)) = (evA x f || anyA x l)
    rw [ev_sp6 x f, any_sp6 x l]
theorem cnt_sp6 (x : Nat → Bool) (m : Nat) : ∀ l : AFL, cntM x m (sp6L l) = cntM x m l
  | .nil => rfl
  | .cons f l => by
    show (match evA x (sp6 f) with | true => wrapM m (cntM x m (sp6L l) + 1) | false => cntM x m (sp6L l)) =
      (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l)
    rw [ev_sp6 x f, cnt_sp6 x m l]
end

mutual
def No6 : AF → Prop
  | .var _ => True
  | .neg f => No6 f
  | .andG l => No6L l
  | .orG l => No6L l
  | .modG m l => Nat.beq m 6 = false ∧ No6L l
def No6L : AFL → Prop
  | .nil => True
  | .cons f l => No6 f ∧ No6L l
end

mutual
/-- **After the split no MOD_6 gate remains.** -/
theorem no6_sp6 : ∀ f : AF, No6 (sp6 f)
  | .var _ => True.intro
  | .neg f => no6_sp6 f
  | .andG l => no6L_sp6 l
  | .orG l => no6L_sp6 l
  | .modG m l => by
    unfold sp6
    match h : Nat.beq m 6 with
    | true => exact ⟨⟨rfl, no6L_sp6 l⟩, ⟨rfl, no6L_sp6 l⟩, True.intro⟩
    | false => exact ⟨h, no6L_sp6 l⟩
theorem no6L_sp6 : ∀ l : AFL, No6L (sp6L l)
  | .nil => True.intro
  | .cons f l => ⟨no6_sp6 f, no6L_sp6 l⟩
end

end LibAccMod6Split

#print axioms LibAccMod6Split.nz6
#print axioms LibAccMod6Split.ev_mod
#print axioms LibAccMod6Split.ev_mod6
#print axioms LibAccMod6Split.ev_sp6
#print axioms LibAccMod6Split.all_sp6
#print axioms LibAccMod6Split.any_sp6
#print axioms LibAccMod6Split.cnt_sp6
#print axioms LibAccMod6Split.no6_sp6
#print axioms LibAccMod6Split.no6L_sp6
