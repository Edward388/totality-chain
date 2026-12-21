/-
  lib/acc/AccMagDnf.lean — T46 shared library, P vs NP cell 5' (hardness magnification), route B2-1 of work/PNP_MAG.md:
  how far a lower bound for ordinary formulas localizes. An oracle gate of fan-in l is replaced by its Shannon
  expansion over the (translated) input formulas: sh O ts is a formula of size + 4 ≤ 2^l·(2·Σ size + 5) (sz_sh) whose
  value is O at the values of ts (ev_sh). tr O g replaces every oracle gate of g this way (ev_tr: same value).
    loc_by_tr   if every oracle formula of size ≤ s and fan-in ≤ l translates to size ≤ s', then a lower bound LB L s'
                for ordinary formulas gives the localized lower bound LBloc L s l.
  So a lower-bound technique for ordinary formulas localizes at fan-in l with a 2^l factor per oracle level: at
  l = polylog this is a quasi-polynomial loss (the cell-3 NQP ⊄ ACC0 route is caught by the barrier there), at
  l = N^ε the loss is 2^(N^ε) and this translation does not localize it.
    sh, sumSz, ev_sh, sz_sh, tr, trL, trLs, ev_tr, loc_by_tr
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagLocal

namespace LibAccMagDnf
open Found.Pnp815 LibAccMagLocal

def ttF : AF := .andG .nil
def ffF : AF := .orG .nil

/-- Shannon expansion of the oracle O over the formulas ts. -/
def sh : (List Bool → Bool) → List AF → AF
  | O, [] => cond (O []) ttF ffF
  | O, t :: ts => .orG (.cons (.andG (.cons t (.cons (sh (fun v => O (true :: v)) ts) .nil)))
      (.cons (.andG (.cons (.neg t) (.cons (sh (fun v => O (false :: v)) ts) .nil))) .nil))

theorem one_le_pow2 : ∀ n : Nat, 1 ≤ 2 ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (one_le_pow2 n)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left (2 ^ n) (by decide : 1 ≤ 2)))

def sumSz : List AF → Nat
  | [] => 0
  | t :: ts => szA t + sumSz ts

theorem ev_sh (x : Nat → Bool) : ∀ (ts : List AF) (O : List Bool → Bool), evA x (sh O ts) = O (ts.map (evA x))
  | [], O => by
    show evA x (cond (O []) ttF ffF) = O []
    cases O [] <;> rfl
  | t :: ts, O => by
    show ((evA x t && (evA x (sh (fun v => O (true :: v)) ts) && true)) ||
      ((!evA x t && (evA x (sh (fun v => O (false :: v)) ts) && true)) || false)) = O (evA x t :: ts.map (evA x))
    rw [ev_sh x ts (fun v => O (true :: v)), ev_sh x ts (fun v => O (false :: v))]
    generalize evA x t = b
    cases b with
    | true => cases O (true :: ts.map (evA x)) <;> rfl
    | false => cases O (false :: ts.map (evA x)) <;> rfl

theorem sz_sh : ∀ (ts : List AF) (O : List Bool → Bool), szA (sh O ts) + 4 ≤ 2 ^ ts.length * (2 * sumSz ts + 5)
  | [], O => by
    show szA (cond (O []) ttF ffF) + 4 ≤ 1 * (2 * 0 + 5)
    cases O [] <;> exact Nat.le_refl 5
  | t :: ts, O => by
    have ha := sz_sh ts (fun v => O (true :: v))
    have hb := sz_sh ts (fun v => O (false :: v))
    show ((szA t + (szA (sh (fun v => O (true :: v)) ts) + 0)) + 1 +
        (((szA t + 1) + (szA (sh (fun v => O (false :: v)) ts) + 0)) + 1 + 0)) + 1 + 4 ≤
      2 ^ ts.length * 2 * (2 * (szA t + sumSz ts) + 5)
    generalize szA (sh (fun v => O (true :: v)) ts) = a at ha ⊢
    generalize szA (sh (fun v => O (false :: v)) ts) = b at hb ⊢
    have hP : 1 ≤ 2 ^ ts.length := one_le_pow2 _
    generalize 2 ^ ts.length = P at ha hb hP ⊢
    generalize sumSz ts = T at ha hb ⊢
    generalize szA t = c
    have e1 : (c + (a + 0)) + 1 + (((c + 1) + (b + 0)) + 1 + 0) + 1 + 4 = 2 * c + ((a + 4) + (b + 4)) := by lib_nat
    have e2 : P * 2 * (2 * (c + T) + 5) = 4 * (P * c) + (P * (2 * T + 5) + P * (2 * T + 5)) := by lib_nat
    rw [e1, e2]
    have h2c : 2 * c ≤ 4 * (P * c) := Nat.le_trans (Nat.mul_le_mul_right c (by decide : 2 ≤ 4))
      (Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul c).symm) (Nat.mul_le_mul_right c hP)))
    exact Nat.add_le_add h2c (Nat.add_le_add ha hb)

mutual
def tr (O : List Bool → Bool) : OF → AF
  | .var i => .var i
  | .neg f => .neg (tr O f)
  | .andG l => .andG (trL O l)
  | .orG l => .orG (trL O l)
  | .modG m l => .modG m (trL O l)
  | .orc l => sh O (trLs O l)
def trL (O : List Bool → Bool) : OFL → AFL
  | .nil => .nil
  | .cons f l => .cons (tr O f) (trL O l)
def trLs (O : List Bool → Bool) : OFL → List AF
  | .nil => []
  | .cons f l => tr O f :: trLs O l
end

mutual
theorem ev_tr (O : List Bool → Bool) (x : Nat → Bool) : ∀ g : OF, evA x (tr O g) = evO O x g
  | .var _ => rfl
  | .neg f => by show (!evA x (tr O f)) = !evO O x f; rw [ev_tr O x f]
  | .andG l => (evL_tr O x l).1
  | .orG l => (evL_tr O x l).2.1
  | .modG m l => by
    show (match cntM x m (trL O l) with | 0 => false | _ + 1 => true) =
      (match cntO O x m l with | 0 => false | _ + 1 => true)
    rw [(evL_tr O x l).2.2.1 m]
  | .orc l => by
    show evA x (sh O (trLs O l)) = O (valO O x l)
    rw [ev_sh, (evL_tr O x l).2.2.2]
theorem evL_tr (O : List Bool → Bool) (x : Nat → Bool) : ∀ l : OFL,
    allA x (trL O l) = allO O x l ∧ anyA x (trL O l) = anyO O x l ∧ (∀ m, cntM x m (trL O l) = cntO O x m l) ∧
      (trLs O l).map (evA x) = valO O x l
  | .nil => ⟨rfl, rfl, fun _ => rfl, rfl⟩
  | .cons f l => by
    have ih := evL_tr O x l
    have hf := ev_tr O x f
    refine ⟨?_, ?_, fun m => ?_, ?_⟩
    · show (evA x (tr O f) && allA x (trL O l)) = (evO O x f && allO O x l); rw [hf, ih.1]
    · show (evA x (tr O f) || anyA x (trL O l)) = (evO O x f || anyO O x l); rw [hf, ih.2.1]
    · show (match evA x (tr O f) with | true => wrapM m (cntM x m (trL O l) + 1) | false => cntM x m (trL O l)) =
        (match evO O x f with | true => wrapM m (cntO O x m l + 1) | false => cntO O x m l)
      rw [hf, ih.2.2.1 m]
    · show evA x (tr O f) :: (trLs O l).map (evA x) = evO O x f :: valO O x l
      rw [hf, ih.2.2.2]
end

/-- **Localization by translation.** -/
theorem loc_by_tr (L : (Nat → Bool) → Bool) (s l s' : Nat)
    (hsz : ∀ O g, szO g ≤ s → fiO g ≤ l → szA (tr O g) ≤ s') (h : LB L s') : LBloc L s l := fun O g hs hl =>
  match h (tr O g) (hsz O g hs hl) with
  | ⟨x, hx⟩ => ⟨x, fun e => hx ((ev_tr O x g).trans e)⟩

end LibAccMagDnf

#print axioms LibAccMagDnf.one_le_pow2
#print axioms LibAccMagDnf.ev_sh
#print axioms LibAccMagDnf.sz_sh
#print axioms LibAccMagDnf.ev_tr
#print axioms LibAccMagDnf.evL_tr
#print axioms LibAccMagDnf.loc_by_tr
