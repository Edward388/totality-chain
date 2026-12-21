/-
  lib/acc/AccMagCor51.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md): the mechanism of CHOPRS
  Corollary 51 (no reduction from a problem whose lower bound localizes to a target with local oracle formulas).
  renO ι h renames the variables of an oracle formula (value at x = value at x ∘ ι; size, leaves, oracle depth and
  fan-in kept). A reduction R is an OV formula (AccMagFix) whose oracle gates are Q-queries on input variables.
  plug h R replaces every query orcV is by h with its variable j renamed to is_j.
    ev_plug      if h computes Q on every query (evO O (x ∘ getN is) h = Q (is.map x)) then evO O x (plug h R) = evV Q x R
    fi_plug      fiO h ≤ l ⇒ fiO (plug h R) ≤ l
    od_plug      odO (plug h R) ≤ odO h
    cor51        a localized lower bound for Ld (LBloc', size S, depth d, fan-in l) and a local formula h for Q
                 exclude every reduction R with size + leaves of plug h R ≤ S
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagPar
import lib.acc.AccMagFix

namespace LibAccMagCor51
open Found.Pnp815 LibAccMagLocal LibAccMagDnf2 LibAccMagUp LibAccMagFix

mutual
def renO (ι : Nat → Nat) : OF → OF
  | .var i => .var (ι i)
  | .neg f => .neg (renO ι f)
  | .andG l => .andG (renL ι l)
  | .orG l => .orG (renL ι l)
  | .modG m l => .modG m (renL ι l)
  | .orc l => .orc (renL ι l)
def renL (ι : Nat → Nat) : OFL → OFL
  | .nil => .nil
  | .cons f l => .cons (renO ι f) (renL ι l)
end

mutual
theorem ev_ren (O : List Bool → Bool) (x : Nat → Bool) (ι : Nat → Nat) : ∀ g : OF, evO O x (renO ι g) = evO O (fun i => x (ι i)) g
  | .var _ => rfl
  | .neg f => by show (!evO O x (renO ι f)) = !evO O (fun i => x (ι i)) f; rw [ev_ren O x ι f]
  | .andG l => (evL_ren O x ι l).1
  | .orG l => (evL_ren O x ι l).2.1
  | .modG m l => by
    show (match cntO O x m (renL ι l) with | 0 => false | _ + 1 => true) =
      (match cntO O (fun i => x (ι i)) m l with | 0 => false | _ + 1 => true)
    rw [(evL_ren O x ι l).2.2.1 m]
  | .orc l => by
    show O (valO O x (renL ι l)) = O (valO O (fun i => x (ι i)) l)
    rw [(evL_ren O x ι l).2.2.2]
theorem evL_ren (O : List Bool → Bool) (x : Nat → Bool) (ι : Nat → Nat) : ∀ l : OFL,
    allO O x (renL ι l) = allO O (fun i => x (ι i)) l ∧ anyO O x (renL ι l) = anyO O (fun i => x (ι i)) l ∧
      (∀ m, cntO O x m (renL ι l) = cntO O (fun i => x (ι i)) m l) ∧ valO O x (renL ι l) = valO O (fun i => x (ι i)) l
  | .nil => ⟨rfl, rfl, fun _ => rfl, rfl⟩
  | .cons f l => by
    have ih := evL_ren O x ι l
    have hf := ev_ren O x ι f
    refine ⟨?_, ?_, fun m => ?_, ?_⟩
    · show (evO O x (renO ι f) && allO O x (renL ι l)) = (evO O (fun i => x (ι i)) f && allO O (fun i => x (ι i)) l)
      rw [hf, ih.1]
    · show (evO O x (renO ι f) || anyO O x (renL ι l)) = (evO O (fun i => x (ι i)) f || anyO O (fun i => x (ι i)) l)
      rw [hf, ih.2.1]
    · show (match evO O x (renO ι f) with | true => wrapM m (cntO O x m (renL ι l) + 1) | false => cntO O x m (renL ι l)) =
        (match evO O (fun i => x (ι i)) f with
          | true => wrapM m (cntO O (fun i => x (ι i)) m l + 1) | false => cntO O (fun i => x (ι i)) m l)
      rw [hf, ih.2.2.1 m]
    · show evO O x (renO ι f) :: valO O x (renL ι l) = evO O (fun i => x (ι i)) f :: valO O (fun i => x (ι i)) l
      rw [hf, ih.2.2.2]
end

mutual
theorem fi_ren (ι : Nat → Nat) : ∀ g : OF, fiO (renO ι g) = fiO g
  | .var _ => rfl
  | .neg f => fi_ren ι f
  | .andG l => (fiL_ren ι l).1
  | .orG l => (fiL_ren ι l).1
  | .modG _ l => (fiL_ren ι l).1
  | .orc l => by
    show Nat.max (lenOL (renL ι l)) (fiOL (renL ι l)) = Nat.max (lenOL l) (fiOL l)
    rw [(fiL_ren ι l).1, (fiL_ren ι l).2]
theorem fiL_ren (ι : Nat → Nat) : ∀ l : OFL, fiOL (renL ι l) = fiOL l ∧ lenOL (renL ι l) = lenOL l
  | .nil => ⟨rfl, rfl⟩
  | .cons f l => by
    refine ⟨?_, congrArg (· + 1) (fiL_ren ι l).2⟩
    show Nat.max (fiO (renO ι f)) (fiOL (renL ι l)) = Nat.max (fiO f) (fiOL l)
    rw [fi_ren ι f, (fiL_ren ι l).1]
end

mutual
theorem od_ren (ι : Nat → Nat) : ∀ g : OF, odO (renO ι g) = odO g
  | .var _ => rfl
  | .neg f => od_ren ι f
  | .andG l => odL_ren ι l
  | .orG l => odL_ren ι l
  | .modG _ l => odL_ren ι l
  | .orc l => congrArg (· + 1) (odL_ren ι l)
theorem odL_ren (ι : Nat → Nat) : ∀ l : OFL, odOL (renL ι l) = odOL l
  | .nil => rfl
  | .cons f l => by
    show Nat.max (odO (renO ι f)) (odOL (renL ι l)) = Nat.max (odO f) (odOL l)
    rw [od_ren ι f, odL_ren ι l]
end

/-- the j-th entry of a list of naturals (0 past the end). -/
def getN : List Nat → Nat → Nat
  | [], _ => 0
  | i :: _, 0 => i
  | _ :: is, j + 1 => getN is j

mutual
/-- replace every Q-query of R by the formula h on the queried variables. -/
def plug (h : OF) : OV → OF
  | .var i => .var i
  | .neg f => .neg (plug h f)
  | .andG l => .andG (plugL h l)
  | .orG l => .orG (plugL h l)
  | .modG m l => .modG m (plugL h l)
  | .orcV is => renO (getN is) h
def plugL (h : OF) : OVL → OFL
  | .nil => .nil
  | .cons f l => .cons (plug h f) (plugL h l)
end

mutual
theorem ev_plug (O : List Bool → Bool) (Q : List Bool → Bool) (h : OF)
    (hQ : ∀ (is : List Nat) (x : Nat → Bool), evO O (fun j => x (getN is j)) h = Q (is.map x)) (x : Nat → Bool) :
    ∀ R : OV, evO O x (plug h R) = evV Q x R
  | .var _ => rfl
  | .neg f => by show (!evO O x (plug h f)) = !evV Q x f; rw [ev_plug O Q h hQ x f]
  | .andG l => (evL_plug O Q h hQ x l).1
  | .orG l => (evL_plug O Q h hQ x l).2.1
  | .modG m l => by
    show (match cntO O x m (plugL h l) with | 0 => false | _ + 1 => true) =
      (match cntV Q x m l with | 0 => false | _ + 1 => true)
    rw [(evL_plug O Q h hQ x l).2.2 m]
  | .orcV is => (ev_ren O x (getN is) h).trans (hQ is x)
theorem evL_plug (O : List Bool → Bool) (Q : List Bool → Bool) (h : OF)
    (hQ : ∀ (is : List Nat) (x : Nat → Bool), evO O (fun j => x (getN is j)) h = Q (is.map x)) (x : Nat → Bool) :
    ∀ l : OVL, allO O x (plugL h l) = allV Q x l ∧ anyO O x (plugL h l) = anyV Q x l ∧
      ∀ m, cntO O x m (plugL h l) = cntV Q x m l
  | .nil => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l => by
    have ih := evL_plug O Q h hQ x l
    have hf := ev_plug O Q h hQ x f
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evO O x (plug h f) && allO O x (plugL h l)) = (evV Q x f && allV Q x l); rw [hf, ih.1]
    · show (evO O x (plug h f) || anyO O x (plugL h l)) = (evV Q x f || anyV Q x l); rw [hf, ih.2.1]
    · show (match evO O x (plug h f) with | true => wrapM m (cntO O x m (plugL h l) + 1) | false => cntO O x m (plugL h l)) =
        (match evV Q x f with | true => wrapM m (cntV Q x m l + 1) | false => cntV Q x m l)
      rw [hf, ih.2.2 m]
end

mutual
theorem fi_plug (h : OF) (l : Nat) (hl : fiO h ≤ l) : ∀ R : OV, fiO (plug h R) ≤ l
  | .var _ => Nat.zero_le l
  | .neg f => fi_plug h l hl f
  | .andG ls => fiL_plug h l hl ls
  | .orG ls => fiL_plug h l hl ls
  | .modG _ ls => fiL_plug h l hl ls
  | .orcV is => by rw [plug, fi_ren]; exact hl
theorem fiL_plug (h : OF) (l : Nat) (hl : fiO h ≤ l) : ∀ ls : OVL, fiOL (plugL h ls) ≤ l
  | .nil => Nat.zero_le l
  | .cons f ls => LibAccModelTr.max_le' (fi_plug h l hl f) (fiL_plug h l hl ls)
end

mutual
theorem od_plug (h : OF) : ∀ R : OV, odO (plug h R) ≤ odO h
  | .var _ => Nat.zero_le _
  | .neg f => od_plug h f
  | .andG ls => odL_plug h ls
  | .orG ls => odL_plug h ls
  | .modG _ ls => odL_plug h ls
  | .orcV is => by rw [plug, od_ren]; exact Nat.le_refl _
theorem odL_plug (h : OF) : ∀ ls : OVL, odOL (plugL h ls) ≤ odO h
  | .nil => Nat.zero_le _
  | .cons f ls => LibAccModelTr.max_le' (od_plug h f) (odL_plug h ls)
end

/-- **The mechanism of CHOPRS Corollary 51.** -/
theorem cor51 (Ld : (Nat → Bool) → Bool) (Q : List Bool → Bool) (S d l : Nat) (hLB : LibAccMagDnf2.LBloc' Ld S d l)
    (O : List Bool → Bool) (h : OF)
    (hQ : ∀ (is : List Nat) (x : Nat → Bool), evO O (fun j => x (getN is j)) h = Q (is.map x))
    (hfi : fiO h ≤ l) (hod : odO h ≤ d) (R : OV) (hR : ∀ x, evV Q x R = Ld x)
    (hS : szO (plug h R) + lvO (plug h R) ≤ S) : False :=
  match hLB O (plug h R) hS (Nat.le_trans (od_plug h R) hod) (fi_plug h l hfi R) with
  | ⟨x, hx⟩ => hx ((ev_plug O Q h hQ x R).trans (hR x))

end LibAccMagCor51

#print axioms LibAccMagCor51.ev_ren
#print axioms LibAccMagCor51.evL_ren
#print axioms LibAccMagCor51.fi_ren
#print axioms LibAccMagCor51.fiL_ren
#print axioms LibAccMagCor51.od_ren
#print axioms LibAccMagCor51.odL_ren
#print axioms LibAccMagCor51.ev_plug
#print axioms LibAccMagCor51.evL_plug
#print axioms LibAccMagCor51.fi_plug
#print axioms LibAccMagCor51.fiL_plug
#print axioms LibAccMagCor51.od_plug
#print axioms LibAccMagCor51.odL_plug
#print axioms LibAccMagCor51.cor51
