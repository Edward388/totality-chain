/-
  T330 piece 1729. found/Pnp1729 -- the honest string passes check (C1) (route (a)-2, PNP_MAP note 91
  progress 378, completeness step H6w-4): the decision form c1_runRD (Pnp1649) ends in three ways: the
  pass exit, the value pass reject with VWhy, or the cover pass reject with an entry having CWhy. When
  VWhy is false (no_vwhy_hon, Pnp1727) and no entry has CWhy (no_cwhy_hon, Pnp1728), only the pass exit
  is left (c1_pass). The cover pass entries with stride W + rI = itemL W T are the block number fields
  of the items read by the value pass (ent_fN), so the two honest facts are about the same fields.

  c1_pass, ent_fN.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1728
import found.Pnp1438

namespace Found.Pnp1729

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1430 (fN)
open Found.Pnp1438 (itemL)
open Found.Pnp1454 (ent)

theorem c1_pass (Pass X V Y : Prop) (Q n : Nat) (CW : List Bool -> Nat -> Prop)
    (h : Pass \/ (X /\ V) \/ (Y /\ Exists fun qs : List Bool => binV qs = Q /\ Exists fun i => i < n /\ CW qs i))
    (hV : Not V) (hC : forall qs : List Bool, binV qs = Q -> forall i, i < n -> Not (CW qs i)) : Pass := by
  cases h with
  | inl p => exact p
  | inr d =>
    cases d with
    | inl a => exact absurd a.2 hV
    | inr a =>
      obtain ⟨qs, eq, i, hi, cw⟩ := a.2
      exact absurd cw (hC qs eq i hi)

theorem ent_fN (xs : List (List Bool)) (k P W rI T i : Nat) (h : W + rI = itemL W T) :
    ent xs k P W rI i = fN xs k (P + i * itemL W T) W 0 := by
  show Found.Pnp1289.rdL xs k (P + i * (W + rI)) W [] = Found.Pnp1289.rdL xs k (P + i * itemL W T + 0 * W) W []
  rw [h, Nat.zero_mul, Nat.add_zero]

end Found.Pnp1729

#print axioms Found.Pnp1729.c1_pass
#print axioms Found.Pnp1729.ent_fN
