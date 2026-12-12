/-
  T330 piece 468. found/Pnp468 -- the step of the depth reduction does not add leaves, and the
  count of mask sets grows with the number of DNFs (route W, algorithmic side: Impagliazzo,
  Matthews and Paturi 2012, Lemma 3.4; bookkeeping for the nested count).

  Replacing leaves one for one (Pnp458 Rep) keeps non-emptiness and the number of leaves (rep_lv),
  negation keeps the number of leaves and non-emptiness (lv_neg, ne_neg), so on every listed
  region the step circuit, and its renaming GR, has at most as many leaves as the circuit
  (lv_stepA, lv_GR). The number cnt m t of masks with at most t marks among m grows with m
  (cnt_succ, cnt_mono).
    * rep_lv, repL_lv, lv_neg, lvL_neg, ne_neg, neL_neg, lv_regC, lv_stepA, lv_GR, cnt_succ,
      cnt_mono.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp467
import found.Pnp337
import found.Pnp365
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp387
import found.Pnp391
import found.Pnp395
import found.Pnp412
import found.Pnp442
import found.Pnp446
import found.Pnp455
import found.Pnp456
import found.Pnp457
import found.Pnp458
import found.Pnp459
import found.Pnp460
import found.Pnp461
import found.Pnp466

namespace Found.Pnp468

open Found.Pnp337 (DNF)
open Found.Pnp365 (get)
open Found.Pnp383 (LC col)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD lvDL)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS)
open Found.Pnp395 (NE NEL len_app lay_ne lv_col)
open Found.Pnp412 (lv_ren)
open Found.Pnp442 (cnt)
open Found.Pnp446 (regs)
open Found.Pnp455 (regOut)
open Found.Pnp456 (AllD)
open Found.Pnp457 (regC app_nil')
open Found.Pnp458 (Rep RepL rep_subL)
open Found.Pnp459 (out_cnf)
open Found.Pnp460 (negC negCL lay_neg alld_neg)
open Found.Pnp461 (kd pre stepC lay_alld lay_allc)
open Found.Pnp466 (GR)
open Found.Pnp467 (regs_mask out_shape)

mutual
/-- One-for-one replacement keeps non-emptiness and the number of leaves. -/
theorem rep_lv : forall (f g : LC), Rep f g -> NE f -> NE g /\ (lvD g).length = (lvD f).length
  | .dnf _, g, ⟨_, e⟩, _ => by subst e; exact ⟨True.intro, rfl⟩
  | .cnf _, g, ⟨_, e⟩, _ => by subst e; exact ⟨True.intro, rfl⟩
  | .orL l, g, ⟨l', e, hr⟩, hn => by
    subst e
    have r := repL_lv l l' hr hn.2
    exact ⟨⟨fun h0 => hn.1 (r.1 h0), r.2.1⟩, r.2.2⟩
  | .andL l, g, ⟨l', e, hr⟩, hn => by
    subst e
    have r := repL_lv l l' hr hn.2
    exact ⟨⟨fun h0 => hn.1 (r.1 h0), r.2.1⟩, r.2.2⟩
theorem repL_lv : forall (l l' : List LC), RepL l l' -> NEL l ->
    (l' = [] -> l = []) /\ NEL l' /\ (lvDL l').length = (lvDL l).length
  | [], l', e, _ => by subst e; exact ⟨fun _ => rfl, True.intro, rfl⟩
  | f :: l, l', ⟨g, r, e, hg, hr⟩, hn => by
    subst e
    have r1 := rep_lv f g hg hn.1
    have r2 := repL_lv l r hr hn.2
    refine ⟨(fun h0 => nomatch h0), ⟨r1.1, r2.2.1⟩, ?_⟩
    show (lvD g ++ lvDL r).length = (lvD f ++ lvDL l).length
    rw [len_app, len_app, r1.2, r2.2.2]
end

mutual
theorem lv_neg : forall f : LC, (lvD (negC f)).length = (lvD f).length
  | .dnf _ => rfl
  | .cnf _ => rfl
  | .orL l => lvL_neg l
  | .andL l => lvL_neg l
theorem lvL_neg : forall l : List LC, (lvDL (negCL l)).length = (lvDL l).length
  | [] => rfl
  | f :: l => by
    show (lvD (negC f) ++ lvDL (negCL l)).length = (lvD f ++ lvDL l).length
    rw [len_app, len_app, lv_neg f, lvL_neg l]
end

theorem negCL_ne : forall l : List LC, Not (l = []) -> Not (negCL l = [])
  | [], h, _ => h rfl
  | _ :: _, _, h0 => nomatch h0

mutual
theorem ne_neg : forall f : LC, NE f -> NE (negC f)
  | .dnf _, _ => True.intro
  | .cnf _, _ => True.intro
  | .orL l, h => ⟨negCL_ne l h.1, neL_neg l h.2⟩
  | .andL l, h => ⟨negCL_ne l h.1, neL_neg l h.2⟩
theorem neL_neg : forall l : List LC, NEL l -> NEL (negCL l)
  | [], _ => True.intro
  | f :: l, h => ⟨ne_neg f h.1, neL_neg l h.2⟩
end

theorem lv_regC (k : Nat) (f : LC) (hn : NE f) (hf : AllD f) (rho : Nat -> Option Bool)
    (pm : List (Nat × Bool) × List Bool) (hm : pm ∈ regs k (lvD f) rho) :
    (lvD (col (regC k f rho pm))).length <= (lvD f).length := by
  have hu := out_shape k (lvD f) rho pm.1 pm.2 (regs_mask k (lvD f) rho pm hm)
  have hrep := rep_subL f (regOut k (lvD f) rho pm.1 pm.2) [] hf hu (out_cnf k (lvD f) rho pm.1 pm.2)
  rw [app_nil'] at hrep
  have r := rep_lv f _ hrep.1 hn
  exact Nat.le_trans (lv_col _ r.1) (Nat.le_of_eq r.2)

/-- The step circuit has at most as many leaves as the circuit. -/
theorem lv_stepA (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f)
    (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool) (hm : pm ∈ regs k (lvD (pre (t + 1) b f)) rho) :
    (lvD (stepC k t b f rho pm)).length <= (lvD f).length := by
  have hn := lay_ne (t + 1) b f hl
  unfold pre at hm
  unfold stepC
  cases e : kd (t + 1) b with
  | true =>
    rw [e] at hm
    exact lv_regC k f hn (lay_alld (t + 1) b f hl e) rho pm hm
  | false =>
    rw [e] at hm
    rw [lv_neg]
    have h1 := lv_regC k (negC f) (ne_neg f hn) (alld_neg f (lay_allc (t + 1) b f hl e)) rho pm hm
    rw [lv_neg] at h1
    exact h1

theorem lv_GR (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f) (v : List (Option Bool))
    (pm : List (Nat × Bool) × List Bool) (hm : pm ∈ regs k (lvD (pre (t + 1) b f)) (get v)) :
    (lvD (GR k t b f v pm)).length <= (lvD f).length := by
  show (lvD (Found.Pnp389.renC _ (stepC k t b f (get v) pm))).length <= (lvD f).length
  rw [lv_ren]
  exact lv_stepA k t b f hl (get v) pm hm

theorem cnt_succ : forall m t : Nat, cnt m t <= cnt (m + 1) t
  | _, 0 => Nat.le_refl _
  | m, t + 1 => Nat.le_add_right (cnt m (t + 1)) (cnt m t)

theorem cnt_mono (t : Nat) : forall (m j : Nat), cnt m t <= cnt (m + j) t
  | _, 0 => Nat.le_refl _
  | m, j + 1 => Nat.le_trans (cnt_mono t m j) (cnt_succ (m + j) t)

end Found.Pnp468

#print axioms Found.Pnp468.rep_lv
#print axioms Found.Pnp468.repL_lv
#print axioms Found.Pnp468.lv_neg
#print axioms Found.Pnp468.lvL_neg
#print axioms Found.Pnp468.negCL_ne
#print axioms Found.Pnp468.ne_neg
#print axioms Found.Pnp468.neL_neg
#print axioms Found.Pnp468.lv_regC
#print axioms Found.Pnp468.lv_stepA
#print axioms Found.Pnp468.lv_GR
#print axioms Found.Pnp468.cnt_succ
#print axioms Found.Pnp468.cnt_mono
