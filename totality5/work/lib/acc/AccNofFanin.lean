/-
  lib/acc/AccNofFanin.lean — T46 shared library, P vs NP cell 5' (round 3, Q1 of work/PNP_MAG.md): the number-on-forehead
  route to SYM∘AND lower bounds, as a statement with the NOF hardness as hypothesis. SumProt part k S F says that F is
  h(Σ_{j ≤ k} c_j) where c_j ≤ S depends only on the variables outside part j (a (k+1)-party protocol in which every
  player announces one number ≤ S; cost (k+1)·log(S+1) bits).
    nof_fanin_lb   if F has no such protocol, every SYM∘AND circuit for F whose AND terms read at most k variables has
                   more than S terms (AccMagNof.nof_sim)
    sum_mono       a protocol with bound S works for every larger bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatLb

namespace LibAccNofFanin
open LibAccMagNof LibAccNechED

def SumProt (part : Nat → Nat) (k S : Nat) (F : (Nat → Bool) → Bool) : Prop :=
  ∃ (c : Nat → (Nat → Bool) → Nat) (h : Nat → Bool),
    (∀ j x x', (∀ i, part i ≠ j → x i = x' i) → c j x = c j x') ∧ (∀ j x, c j x ≤ S) ∧
    ∀ x, F x = h (sI (fun j => c j x) (k + 1))

theorem sum_mono (part : Nat → Nat) (k S S' : Nat) (hS : S ≤ S') (F : (Nat → Bool) → Bool)
    (h : SumProt part k S F) : SumProt part k S' F :=
  match h with
  | ⟨c, g, h1, h2, h3⟩ => ⟨c, g, h1, fun j x => Nat.le_trans (h2 j x) hS, h3⟩

/-- **Fan-in lower bound from NOF hardness.** -/
theorem nof_fanin_lb (part : Nat → Nat) (k S : Nat) (F : (Nat → Bool) → Bool) (hard : ¬ SumProt part k S F)
    (h : Nat → Bool) (Ts : List (List Nat)) (hk : AllLen k Ts) (hF : ∀ x, F x = h (cntT x Ts)) : S < Ts.length :=
  match Nat.lt_or_ge S Ts.length with
  | .inl hl => hl
  | .inr hge =>
    have hs := nof_sim part k h Ts hk
    absurd ⟨fun j x => cntJ part k x j Ts, h, fun j x x' hx => hs.2.1 j x x' hx,
      fun j x => Nat.le_trans (hs.2.2 j x) hge, fun x => (hF x).trans (hs.1 x)⟩ hard

end LibAccNofFanin

#print axioms LibAccNofFanin.sum_mono
#print axioms LibAccNofFanin.nof_fanin_lb
