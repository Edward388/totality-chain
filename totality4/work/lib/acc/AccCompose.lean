/-
  lib/acc/AccCompose.lean — T46 shared library, P vs NP cell 3 (ACC0 A3-SAT), window 5 request M3 (2026-12-20 09:06):
  composing a verifier with a formula inside the ACC0 model of found/Pnp815. substA σ f replaces every variable i of f
  by the formula σ i. Its value is f at the assignment i ↦ σ i (ev_sub), its size is at most szA f + lvA f · S when
  every σ i has size ≤ S (sz_sub; lvA counts variable leaves, since a variable has size 0), its depth at most
  dpA f + D when every σ i has depth ≤ D (dp_sub), and MOD gates keep modulus ≤ M (mod_sub).
  compose R dec pos f: the decision formula dec reads random bits at variables i < R and the answer to query j at
  variable R + j; the answer is f with its variable b replaced by the position circuit pos j b (bit b of the j-th
  query position, a formula in the random bits). ev_compose: evA x (compose R dec pos f) = evA y dec where y i = x i for
  i < R and y (R + j) = f evaluated at the bits evA x (pos j b). sz_compose, dp_compose, mod_compose: size
  ≤ szA dec + lvA dec · (szA f + lvA f · Sp), depth ≤ dpA dec + (dpA f + Dp), modulus ≤ M. sat_compose: the composed
  formula is satisfiable (by any x false outside K) iff the verifier accepts some such random string.
    substA, substL, lvA, lvL, ev_congr, ev_sub, sz_sub, dp_sub, mod_sub, compose, ev_compose, sz_compose,
    dp_compose, mod_compose, sat_compose
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModelTr

namespace LibAccCompose
open Found.Pnp815 LibAccModelTr LibAccToLC

mutual
def substA (σ : Nat → AF) : AF → AF
  | .var i => σ i
  | .neg f => .neg (substA σ f)
  | .andG l => .andG (substL σ l)
  | .orG l => .orG (substL σ l)
  | .modG m l => .modG m (substL σ l)
def substL (σ : Nat → AF) : AFL → AFL
  | .nil => .nil
  | .cons f l => .cons (substA σ f) (substL σ l)
end

-- The number of variable leaves.
mutual
def lvA : AF → Nat
  | .var _ => 1
  | .neg f => lvA f
  | .andG l => lvL l
  | .orG l => lvL l
  | .modG _ l => lvL l
def lvL : AFL → Nat
  | .nil => 0
  | .cons f l => lvA f + lvL l
end

mutual
theorem ev_congr (x y : Nat → Bool) (h : ∀ i, x i = y i) : ∀ f : AF, evA x f = evA y f
  | .var i => h i
  | .neg f => by show (!evA x f) = !evA y f; rw [ev_congr x y h f]
  | .andG l => (evL_congr x y h l).1
  | .orG l => (evL_congr x y h l).2.1
  | .modG m l => by
    show (match cntM x m l with | 0 => false | _ + 1 => true) = (match cntM y m l with | 0 => false | _ + 1 => true)
    rw [(evL_congr x y h l).2.2 m]
theorem evL_congr (x y : Nat → Bool) (h : ∀ i, x i = y i) : ∀ l : AFL,
    allA x l = allA y l ∧ anyA x l = anyA y l ∧ ∀ m, cntM x m l = cntM y m l
  | .nil => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l => by
    have ih := evL_congr x y h l
    have hf := ev_congr x y h f
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evA x f && allA x l) = (evA y f && allA y l); rw [hf, ih.1]
    · show (evA x f || anyA x l) = (evA y f || anyA y l); rw [hf, ih.2.1]
    · show (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l) =
        (match evA y f with | true => wrapM m (cntM y m l + 1) | false => cntM y m l)
      rw [hf, ih.2.2 m]
end

mutual
theorem ev_sub (σ : Nat → AF) (x : Nat → Bool) : ∀ f : AF, evA x (substA σ f) = evA (fun i => evA x (σ i)) f
  | .var _ => rfl
  | .neg f => by
    show (!evA x (substA σ f)) = !evA (fun i => evA x (σ i)) f; rw [ev_sub σ x f]
  | .andG l => (evL_sub σ x l).1
  | .orG l => (evL_sub σ x l).2.1
  | .modG m l => by
    show (match cntM x m (substL σ l) with | 0 => false | _ + 1 => true) =
      (match cntM (fun i => evA x (σ i)) m l with | 0 => false | _ + 1 => true)
    rw [(evL_sub σ x l).2.2 m]
theorem evL_sub (σ : Nat → AF) (x : Nat → Bool) : ∀ l : AFL,
    allA x (substL σ l) = allA (fun i => evA x (σ i)) l ∧ anyA x (substL σ l) = anyA (fun i => evA x (σ i)) l ∧
      ∀ m, cntM x m (substL σ l) = cntM (fun i => evA x (σ i)) m l
  | .nil => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l => by
    have ih := evL_sub σ x l
    have hf := ev_sub σ x f
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evA x (substA σ f) && allA x (substL σ l)) = (evA (fun i => evA x (σ i)) f && allA (fun i => evA x (σ i)) l)
      rw [hf, ih.1]
    · show (evA x (substA σ f) || anyA x (substL σ l)) = (evA (fun i => evA x (σ i)) f || anyA (fun i => evA x (σ i)) l)
      rw [hf, ih.2.1]
    · show (match evA x (substA σ f) with | true => wrapM m (cntM x m (substL σ l) + 1) | false => cntM x m (substL σ l)) =
        (match evA (fun i => evA x (σ i)) f with
          | true => wrapM m (cntM (fun i => evA x (σ i)) m l + 1) | false => cntM (fun i => evA x (σ i)) m l)
      rw [hf, ih.2.2 m]
end

theorem ar_s1 (s a L S : Nat) (h : s ≤ a + L * S) : s + 1 ≤ (a + 1) + L * S :=
  Nat.le_trans (Nat.succ_le_succ h) (Nat.le_of_eq (by lib_nat))

mutual
theorem sz_sub (σ : Nat → AF) (S : Nat) (hS : ∀ i, szA (σ i) ≤ S) : ∀ f : AF, szA (substA σ f) ≤ szA f + lvA f * S
  | .var i => Nat.le_trans (hS i) (Nat.le_of_eq (by show S = 0 + 1 * S; lib_nat))
  | .neg f => ar_s1 _ _ _ _ (sz_sub σ S hS f)
  | .andG l => ar_s1 _ _ _ _ (szL_sub σ S hS l)
  | .orG l => ar_s1 _ _ _ _ (szL_sub σ S hS l)
  | .modG _ l => ar_s1 _ _ _ _ (szL_sub σ S hS l)
theorem szL_sub (σ : Nat → AF) (S : Nat) (hS : ∀ i, szA (σ i) ≤ S) : ∀ l : AFL, szL (substL σ l) ≤ szL l + lvL l * S
  | .nil => Nat.zero_le _
  | .cons f l => by
    show szA (substA σ f) + szL (substL σ l) ≤ (szA f + szL l) + (lvA f + lvL l) * S
    refine Nat.le_trans (Nat.add_le_add (sz_sub σ S hS f) (szL_sub σ S hS l)) (Nat.le_of_eq ?_)
    generalize szA f = a; generalize szL l = b; generalize lvA f = c; generalize lvL l = d; lib_nat
end

theorem ar_d1 (s a D : Nat) (h : s ≤ a + D) : s + 1 ≤ (a + 1) + D :=
  Nat.le_trans (Nat.succ_le_succ h) (Nat.le_of_eq (by lib_nat))

mutual
theorem dp_sub (σ : Nat → AF) (D : Nat) (hD : ∀ i, dpA (σ i) ≤ D) : ∀ f : AF, dpA (substA σ f) ≤ dpA f + D
  | .var i => Nat.le_trans (hD i) (Nat.le_of_eq (Nat.zero_add D).symm)
  | .neg f => dp_sub σ D hD f
  | .andG l => ar_d1 _ _ _ (dpL_sub σ D hD l)
  | .orG l => ar_d1 _ _ _ (dpL_sub σ D hD l)
  | .modG _ l => ar_d1 _ _ _ (dpL_sub σ D hD l)
theorem dpL_sub (σ : Nat → AF) (D : Nat) (hD : ∀ i, dpA (σ i) ≤ D) : ∀ l : AFL, dpL (substL σ l) ≤ dpL l + D
  | .nil => Nat.zero_le _
  | .cons f l => by
    show Nat.max (dpA (substA σ f)) (dpL (substL σ l)) ≤ Nat.max (dpA f) (dpL l) + D
    exact max_le' (Nat.le_trans (dp_sub σ D hD f) (Nat.add_le_add_right (max_le_l _ _) D))
      (Nat.le_trans (dpL_sub σ D hD l) (Nat.add_le_add_right (max_le_r _ _) D))
end

mutual
theorem mod_sub (σ : Nat → AF) (M : Nat) (hM : ∀ i, ModLe M (σ i)) : ∀ f : AF, ModLe M f → ModLe M (substA σ f)
  | .var i, _ => hM i
  | .neg f, h => mod_sub σ M hM f h
  | .andG l, h => modL_sub σ M hM l h
  | .orG l, h => modL_sub σ M hM l h
  | .modG _ l, h => ⟨h.1, modL_sub σ M hM l h.2⟩
theorem modL_sub (σ : Nat → AF) (M : Nat) (hM : ∀ i, ModLe M (σ i)) : ∀ l : AFL, ModLeL M l → ModLeL M (substL σ l)
  | .nil, _ => True.intro
  | .cons f l, h => ⟨mod_sub σ M hM f h.1, modL_sub σ M hM l h.2⟩
end

/-- The substitution used by compose: random bits stay, answer j becomes f at the position circuits pos j. -/
def cmpS (R : Nat) (pos : Nat → Nat → AF) (f : AF) (i : Nat) : AF :=
  cond (Nat.blt i R) (.var i) (substA (pos (i - R)) f)

/-- **The verifier dec with every query answered by the formula f.** -/
def compose (R : Nat) (dec : AF) (pos : Nat → Nat → AF) (f : AF) : AF := substA (cmpS R pos f) dec

/-- The assignment the verifier sees: random bits from x, answers = f at the decoded query positions. -/
def vasg (R : Nat) (pos : Nat → Nat → AF) (f : AF) (x : Nat → Bool) (i : Nat) : Bool :=
  cond (Nat.blt i R) (x i) (evA (fun b => evA x (pos (i - R) b)) f)

theorem ev_compose (R : Nat) (dec : AF) (pos : Nat → Nat → AF) (f : AF) (x : Nat → Bool) :
    evA x (compose R dec pos f) = evA (vasg R pos f x) dec := by
  unfold compose
  rw [ev_sub]
  apply ev_congr
  intro i
  show evA x (cond (Nat.blt i R) (.var i) (substA (pos (i - R)) f)) = cond (Nat.blt i R) (x i) _
  cases Nat.blt i R with
  | true => rfl
  | false => exact ev_sub (pos (i - R)) x f

theorem sz_compose (R : Nat) (dec : AF) (pos : Nat → Nat → AF) (f : AF) (Sp : Nat) (hp : ∀ j b, szA (pos j b) ≤ Sp) :
    szA (compose R dec pos f) ≤ szA dec + lvA dec * (szA f + lvA f * Sp) := by
  refine sz_sub _ _ (fun i => ?_) dec
  show szA (cond (Nat.blt i R) (.var i) (substA (pos (i - R)) f)) ≤ _
  cases Nat.blt i R with
  | true => exact Nat.zero_le _
  | false => exact sz_sub (pos (i - R)) Sp (hp (i - R)) f

theorem dp_compose (R : Nat) (dec : AF) (pos : Nat → Nat → AF) (f : AF) (Dp : Nat) (hp : ∀ j b, dpA (pos j b) ≤ Dp) :
    dpA (compose R dec pos f) ≤ dpA dec + (dpA f + Dp) := by
  refine dp_sub _ _ (fun i => ?_) dec
  show dpA (cond (Nat.blt i R) (.var i) (substA (pos (i - R)) f)) ≤ _
  cases Nat.blt i R with
  | true => exact Nat.zero_le _
  | false => exact dp_sub (pos (i - R)) Dp (hp (i - R)) f

theorem mod_compose (R M : Nat) (dec : AF) (pos : Nat → Nat → AF) (f : AF) (hd : ModLe M dec) (hf : ModLe M f)
    (hp : ∀ j b, ModLe M (pos j b)) : ModLe M (compose R dec pos f) := by
  refine mod_sub _ _ (fun i => ?_) dec hd
  show ModLe M (cond (Nat.blt i R) (.var i) (substA (pos (i - R)) f))
  cases Nat.blt i R with
  | true => exact True.intro
  | false => exact mod_sub (pos (i - R)) M (hp (i - R)) f hf

/-- **Satisfiability of the composed formula = acceptance of the verifier** (same x on both sides). -/
theorem sat_compose (R : Nat) (dec : AF) (pos : Nat → Nat → AF) (f : AF) (P : (Nat → Bool) → Prop) :
    (∃ x, P x ∧ evA x (compose R dec pos f) = true) ↔ (∃ x, P x ∧ evA (vasg R pos f x) dec = true) :=
  ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (ev_compose R dec pos f x).symm.trans h⟩,
   fun ⟨x, hx, h⟩ => ⟨x, hx, (ev_compose R dec pos f x).trans h⟩⟩

end LibAccCompose

#print axioms LibAccCompose.ev_congr
#print axioms LibAccCompose.evL_congr
#print axioms LibAccCompose.ev_sub
#print axioms LibAccCompose.evL_sub
#print axioms LibAccCompose.ar_s1
#print axioms LibAccCompose.sz_sub
#print axioms LibAccCompose.szL_sub
#print axioms LibAccCompose.ar_d1
#print axioms LibAccCompose.dp_sub
#print axioms LibAccCompose.dpL_sub
#print axioms LibAccCompose.mod_sub
#print axioms LibAccCompose.modL_sub
#print axioms LibAccCompose.ev_compose
#print axioms LibAccCompose.sz_compose
#print axioms LibAccCompose.dp_compose
#print axioms LibAccCompose.mod_compose
#print axioms LibAccCompose.sat_compose
