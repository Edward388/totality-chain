/-
  lib/acc/AccUnitPick.lean — T46 shared library, P vs NP cell 5' (round 1298, unit route for W66, picking units).
  unit_pick: candidate units U j (j < m) of a depth-2 MOD_6 circuit (large gates L, small gates G, top reading the
  number of gates on mod 6, computing the second count bit), each satisfying the per-unit conditions (distinct
  positions below n, neutral on L, count step 1 mod 4), pairwise disjoint; conflict = equal index or some small gate
  reads both units (shareU). If every candidate conflicts with at most K candidates, then m < 11 (K + 1).
  Greedy (AccGreedyR) picks eleven pairwise conflict-free units, which AccUnitAll.unit_circ_any rules out.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGreedyR
import lib.acc.AccUnitAll
namespace LibAccUnitPick
open LibMod (md)
open LibAccXm6W (cntGW)
open LibAccSqAdd (wAt)
open LibAccUnitW (csum Nodup LtL)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitCirc (Neut DL ZL SepL Hd PW)
open LibAccIndepGreedy (cnt AllP allP_mono beq_false_ne or_false_l and_false_c)
open LibAccGreedyR (greedyR PWR pw_greedyR len_greedyR allP_greedyR)

/-- All positions of ps have weight 0 (Boolean). -/
def zlB (ws : List Nat) : List Nat → Bool
  | [] => true
  | i :: ps => Nat.beq (wAt ws i) 0 && zlB ws ps

/-- Some gate of G reads a position of ps and a position of qs. -/
def shareU : List (List Nat × Nat) → List Nat → List Nat → Bool
  | [], _, _ => false
  | (ws, _) :: G, ps, qs => (!zlB ws ps && !zlB ws qs) || shareU G ps qs

theorem zl_of (ws : List Nat) : ∀ ps : List Nat, zlB ws ps = true → ZL ws ps
  | [], _ => trivial
  | i :: ps, h => by
    cases e1 : Nat.beq (wAt ws i) 0
    · have h' : (Nat.beq (wAt ws i) 0 && zlB ws ps) = true := h
      rw [e1] at h'; exact Bool.noConfusion h'
    · have h' : (Nat.beq (wAt ws i) 0 && zlB ws ps) = true := h
      rw [e1] at h'
      exact ⟨LibMod.beq_true e1, zl_of ws ps h'⟩

theorem not_false {b : Bool} (h : (!b) = false) : b = true := by cases b; exact Bool.noConfusion h; rfl

theorem sep_of : ∀ (G : List (List Nat × Nat)) (ps qs : List Nat), shareU G ps qs = false → SepL ps qs G
  | [], _, _, _ => trivial
  | (ws, _) :: G, ps, qs, h => by
    have h2 := or_false_l h
    refine ⟨?_, sep_of G ps qs h2.2⟩
    cases and_false_c h2.1 with
    | inl a => exact Or.inl (zl_of ws ps (not_false a))
    | inr b => exact Or.inr (zl_of ws qs (not_false b))

def cfU (G : List (List Nat × Nat)) (U : Nat → LibAccUnitCirc.Unit) (p q : Nat) : Bool := Nat.beq q p || shareU G (U p).1 (U q).1

theorem cfU_refl (G : List (List Nat × Nat)) (U : Nat → LibAccUnitCirc.Unit) (p : Nat) : cfU G U p p = true := by
  unfold cfU; rw [LibMod.beq_self]; rfl

def ups : Nat → List Nat
  | 0 => []
  | m + 1 => m :: ups m

theorem len_ups : ∀ m : Nat, (ups m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (len_ups m)

theorem lt_ups : ∀ m : Nat, AllP (fun j => j < m) (ups m)
  | 0 => trivial
  | m + 1 => ⟨Nat.lt_succ_self m, allP_mono (fun _ h => Nat.lt_succ_of_lt h) _ (lt_ups m)⟩

def mapU (U : Nat → LibAccUnitCirc.Unit) : List Nat → List LibAccUnitCirc.Unit
  | [] => []
  | j :: l => U j :: mapU U l

def tk : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, j :: l => j :: tk k l

theorem len_tk : ∀ (k : Nat) (l : List Nat), k ≤ l.length → (tk k l).length = k
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, _ :: l, h => congrArg Nat.succ (len_tk k l (Nat.le_of_succ_le_succ h))

theorem allP_tk {P : Nat → Prop} : ∀ (k : Nat) (l : List Nat), AllP P l → AllP P (tk k l)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | k + 1, _ :: l, h => ⟨h.1, allP_tk k l h.2⟩

theorem pwr_tk (cf : Nat → Nat → Bool) : ∀ (k : Nat) (l : List Nat), PWR cf l → PWR cf (tk k l)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | k + 1, _ :: l, h => ⟨allP_tk k l h.1, pwr_tk cf k l h.2⟩

theorem len_mapU (U : Nat → LibAccUnitCirc.Unit) : ∀ l : List Nat, (mapU U l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_mapU U l)

theorem hd_of (n : Nat) (G : List (List Nat × Nat)) (U : Nat → LibAccUnitCirc.Unit) (m : Nat)
    (hdis : ∀ p q, p < m → q < m → p ≠ q → DL (U q).1 (U p).1) (p : Nat) (hp : p < m) :
    ∀ l : List Nat, AllP (fun j => j < m) l → AllP (fun q => cfU G U p q = false) l → Hd G (U p) (mapU U l)
  | [], _, _ => trivial
  | q :: l, hl, h => by
    have e2 := or_false_l h.1
    have hpq : p ≠ q := fun e => beq_false_ne e2.1 e.symm
    exact ⟨⟨hdis p q hp hl.1 hpq, hdis q p hl.1 hp (fun e => hpq e.symm), sep_of G _ _ e2.2⟩,
      hd_of n G U m hdis p hp l hl.2 h.2⟩

theorem pw_of (n : Nat) (L G : List (List Nat × Nat)) (U : Nat → LibAccUnitCirc.Unit) (m : Nat)
    (hu : ∀ j, j < m → Nodup (U j).1 ∧ LtL n (U j).1 ∧ Neut (U j) L ∧ md 4 (csum (U j).1 (U j).2.2 + 3 * csum (U j).1 (U j).2.1) = 1)
    (hdis : ∀ p q, p < m → q < m → p ≠ q → DL (U q).1 (U p).1) :
    ∀ l : List Nat, AllP (fun j => j < m) l → PWR (cfU G U) l → PW n L G (mapU U l)
  | [], _, _ => trivial
  | p :: l, hl, h => ⟨hu p hl.1, hd_of n G U m hdis p hl.1 l hl.2 h.1, pw_of n L G U m hu hdis l hl.2 h.2⟩

/-- **unit_pick.** -/
theorem unit_pick (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (U : Nat → LibAccUnitCirc.Unit) (m K : Nat)
    (hu : ∀ j, j < m → Nodup (U j).1 ∧ LtL n (U j).1 ∧ Neut (U j) L ∧ md 4 (csum (U j).1 (U j).2.2 + 3 * csum (U j).1 (U j).2.1) = 1)
    (hdis : ∀ p q, p < m → q < m → p ≠ q → DL (U q).1 (U p).1)
    (hK : AllP (fun p => cnt (cfU G U p) (ups m) ≤ K) (ups m)) : m < 11 * (K + 1) := by
  cases Nat.lt_or_ge m (11 * (K + 1)) with
  | inl h => exact h
  | inr h =>
    have hg := len_greedyR (cfU G U) (cfU_refl G U) K m (ups m) (by rw [len_ups]; exact Nat.le_refl m) hK
    rw [len_ups] at hg
    generalize hgd : greedyR (cfU G U) m (ups m) = g at hg
    have h11 : 11 ≤ g.length := by
      cases Nat.lt_or_ge g.length 11 with
      | inr q => exact q
      | inl q =>
        have : (K + 1) * g.length < (K + 1) * 11 := Nat.mul_lt_mul_of_pos_left q (Nat.succ_pos K)
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h hg) (Nat.lt_of_lt_of_le this (Nat.le_of_eq (Nat.mul_comm (K + 1) 11))))
          (Nat.lt_irrefl _)
    have hlt : AllP (fun j => j < m) g := hgd ▸ allP_greedyR (cfU G U) m (ups m) (lt_ups m)
    have hpw : PWR (cfU G U) g := hgd ▸ pw_greedyR (cfU G U) m (ups m)
    exact (LibAccUnitAll.unit_circ_any n L G psi hc x hx (mapU U (tk 11 g))
      (by rw [len_mapU, len_tk 11 g h11])
      (pw_of n L G U m hu hdis (tk 11 g) (allP_tk 11 g hlt) (pwr_tk _ 11 g hpw))).elim

end LibAccUnitPick

#print axioms LibAccUnitPick.zl_of
#print axioms LibAccUnitPick.not_false
#print axioms LibAccUnitPick.sep_of
#print axioms LibAccUnitPick.cfU_refl
#print axioms LibAccUnitPick.len_ups
#print axioms LibAccUnitPick.lt_ups
#print axioms LibAccUnitPick.len_tk
#print axioms LibAccUnitPick.allP_tk
#print axioms LibAccUnitPick.pwr_tk
#print axioms LibAccUnitPick.len_mapU
#print axioms LibAccUnitPick.hd_of
#print axioms LibAccUnitPick.pw_of
#print axioms LibAccUnitPick.unit_pick
