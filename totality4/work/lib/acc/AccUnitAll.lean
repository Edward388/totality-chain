/-
  lib/acc/AccUnitAll.lean — T46 shared library, P vs NP cell 5' (round 1296, unit route for W66, base input).
  unit_circ_any: the base input x0 of AccUnitCirc.unit_circ (all units in state a) is built from any input x by
  applying all the a-patches (apAll); patches of a unit are idempotent (ap_idem) and commute with the patches of the
  other units (apAll_comm), so Zs holds. So eleven units satisfying AccUnitCirc.PW give a contradiction as soon as
  some input of length n exists. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitCirc
namespace LibAccUnitAll
open LibMod (md)
open LibAccXm6W (cntGW)
open LibAccSqAdd (setB)
open LibAccPatch (ap NotIn Disj ap_comm set_ap)
open LibAccUnitW (mk NotInL Nodup notIn_mk len_ap)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitCirc (A Hd PW Zs disj_mk unit_circ)

theorem setB_idem : ∀ (x : List Bool) (i : Nat) (a : Bool), setB (setB x i a) i a = setB x i a
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | b :: x, i + 1, a => by show b :: setB (setB x i a) i a = b :: setB x i a; rw [setB_idem x i a]

theorem ap_idem (f : Nat → Bool) : ∀ (ps : List Nat) (x : List Bool), Nodup ps → ap (ap x (mk ps f)) (mk ps f) = ap x (mk ps f)
  | [], _, _ => rfl
  | i :: ps, x, hd => by
    show ap (setB (ap (setB x i (f i)) (mk ps f)) i (f i)) (mk ps f) = ap (setB x i (f i)) (mk ps f)
    rw [set_ap i (f i) (mk ps f) _ (notIn_mk i f ps hd.1), setB_idem, ap_idem f ps _ hd.2]

def apAll : List Bool → List LibAccUnitCirc.Unit → List Bool
  | x, [] => x
  | x, u :: us => apAll (ap x (A u)) us

/-- u's positions are disjoint from those of every unit in us. -/
def DAll (u : LibAccUnitCirc.Unit) : List LibAccUnitCirc.Unit → Prop
  | [] => True
  | w :: ws => LibAccUnitCirc.DL w.1 u.1 ∧ LibAccUnitCirc.DL u.1 w.1 ∧ DAll u ws

theorem dall_of (G : List (List Nat × Nat)) (u : LibAccUnitCirc.Unit) : ∀ us, Hd G u us → DAll u us
  | [], _ => trivial
  | _ :: ws, h => ⟨h.1.1, h.1.2.1, dall_of G u ws h.2⟩

theorem apAll_comm (u : LibAccUnitCirc.Unit) : ∀ (us : List LibAccUnitCirc.Unit) (y : List Bool), DAll u us →
    ap (apAll y us) (A u) = apAll (ap y (A u)) us
  | [], _, _ => rfl
  | w :: ws, y, h => by
    show ap (apAll (ap y (A w)) ws) (A u) = apAll (ap (ap y (A u)) (A w)) ws
    rw [apAll_comm u ws _ h.2.2, ap_comm (A w) (A u) y (disj_mk _ _ _ _ h.1)]

theorem len_apAll : ∀ (us : List LibAccUnitCirc.Unit) (y : List Bool), (apAll y us).length = y.length
  | [], _ => rfl
  | u :: us, y => by show (apAll (ap y (A u)) us).length = y.length; rw [len_apAll us, len_ap]

theorem zs_apAll (n : Nat) (L G : List (List Nat × Nat)) : ∀ (us : List LibAccUnitCirc.Unit) (y : List Bool), PW n L G us →
    Zs (apAll y us) us
  | [], _, _ => trivial
  | u :: us, y, hp => by
    refine ⟨?_, zs_apAll n L G us (ap y (A u)) hp.2.2⟩
    show ap (apAll (ap y (A u)) us) (A u) = apAll (ap y (A u)) us
    rw [apAll_comm u us _ (dall_of G u us hp.2.1)]
    show apAll (ap (ap y (mk u.1 u.2.1)) (mk u.1 u.2.1)) us = apAll (ap y (mk u.1 u.2.1)) us
    rw [ap_idem u.2.1 u.1 y hp.1.1]

/-- **unit_circ_any.** -/
theorem unit_circ_any (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (us : List LibAccUnitCirc.Unit) (hl : us.length = 11) (hp : PW n L G us) : False :=
  unit_circ n L G psi hc (apAll x us) (by rw [len_apAll]; exact hx) us hl hp (zs_apAll n L G us x hp)

end LibAccUnitAll

#print axioms LibAccUnitAll.setB_idem
#print axioms LibAccUnitAll.ap_idem
#print axioms LibAccUnitAll.dall_of
#print axioms LibAccUnitAll.apAll_comm
#print axioms LibAccUnitAll.len_apAll
#print axioms LibAccUnitAll.zs_apAll
#print axioms LibAccUnitAll.unit_circ_any
