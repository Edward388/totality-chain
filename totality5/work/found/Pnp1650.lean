/-
  T330 piece 1650. found/Pnp1650 -- honest cells rule out the reject reasons (route (a)-2, PNP_MAP
  note 91 progress 292, completeness step H1): the reject reasons IWhy (Pnp1641), VWhy (Pnp1642) and
  CWhy (Pnp1646) of check (C1) are false when the cells read by the check carry honest values. HonI is
  the honest cell condition of one item: the predecessor cell is one below the node, the start pc of
  the item is the pc cell of the predecessor and at most the program length, the record checks pass,
  the end pc of the simulation is the pc cell of the node, and every pre-check and readout check
  passes. The statements are about cell values only, so they do not depend on how the cells are laid
  out on the strings.

  HonI, no_iwhy, no_vwhy, no_cwhy.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1642
import found.Pnp1646
import found.Pnp1378
import found.Pnp1339

namespace Found.Pnp1650

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1304 (mnL)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA)
open Found.Pnp1437 (itemP)
open Found.Pnp1438 (itemL)
open Found.Pnp1446 (jE)
open Found.Pnp1454 (ent)
open Found.Pnp1456 (memL)

/-- The honest cell condition of one item at position Q with configuration c. -/
def HonI (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool) (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (Pg : List IIns) (Q : Nat) (c : Cfg) : Prop :=
  binV (fN xs k Q W 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) + 1 /\
  binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []))) W []) = binV (fN xs k (Q + 1 * W) W 0) /\
  binV (fN xs k (Q + 1 * W) W 0) <= Pg.length /\
  allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps K0 P1 P2 Hh T = true /\
  binV (rdL xs k (binV (rA ps (fN xs k Q W 0))) W []) = mnL (irunW m xs Pg b c).pc Pg.length /\
  (forall r, r < T -> Found.Pnp1596.coRd xs k s W W ((itemP Q W) + 8 * W * T) Q0 Q1 Cl (fN xs k Q W 0) r = true) /\
  (forall r, r < T -> okOC xs k (oC ((itemP Q W) + 8 * W * T) W r) W W (psO r) (psG r) (fN xs k Q W 0)
    ((irunW m xs Pg b c).regs r) = true)

/-- Honest cells rule out the reject reason of one item. -/
theorem no_iwhy (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool) (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (Pg : List IIns) (Q : Nat) (c : Cfg)
    (h : HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c) :
    Not (Found.Pnp1641.IWhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c) := by
  obtain ⟨hpd, hS, hle, hA, hE, hco, hok⟩ := h
  have hinc : Found.Pnp1371.incB (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) (fN xs k Q W 0) = true :=
    Found.Pnp1378.incB_comp _ _
      ((Found.Pnp1339.len_rdL xs k (Q + 0 * W) W).trans (Found.Pnp1339.len_rdL xs k _ W).symm) hpd
  intro hw
  cases hw with
  | inl pr =>
    cases pr with
    | inl f => exact nomatch (hinc.symm.trans f)
    | inr g =>
      have e := g.2
      rw [hS, Found.Pnp1353.eqB_refl] at e
      exact nomatch e
  | inr d =>
    cases d with
    | inl lt => exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle lt)
    | inr bl =>
      cases bl with
      | inl f => exact nomatch (hA.symm.trans f)
      | inr d2 =>
        cases d2 with
        | inl e =>
          rw [hE, Found.Pnp1353.eqB_refl] at e
          exact nomatch e
        | inr d3 =>
          obtain ⟨r, hr, w⟩ := d3
          cases w with
          | inl f => exact nomatch ((hco r hr).symm.trans f)
          | inr f => exact nomatch ((hok r hr).symm.trans f)

/-- Honest items, no J overlap and increasing nodes rule out the reject reason of the value pass. -/
theorem no_vwhy (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool) (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (Pg : List IIns) (cf : Nat -> Cfg) (PJ nJ Q n : Nat)
    (hI : forall i, i < n -> HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg (Q + i * itemL W T)
      (cf (Q + i * itemL W T)))
    (hJ : forall i, i < n -> forall e, e < nJ -> binV (jE xs k PJ W e) ≠ binV (fN xs k (Q + i * itemL W T) W 0))
    (hord : forall i, i + 1 < n -> binV (fN xs k (Q + i * itemL W T) W 0) < binV (fN xs k (Q + (i + 1) * itemL W T) W 0)) :
    Not (Found.Pnp1642.VWhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg cf PJ nJ Q n) := by
  intro hw
  cases hw with
  | inl d =>
    obtain ⟨i, hi, w⟩ := d
    cases w with
    | inl iw => exact no_iwhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg _ _ (hI i hi) iw
    | inr je =>
      obtain ⟨e, he, eq⟩ := je
      exact hJ i hi e he eq
  | inr d =>
    obtain ⟨i, hi, le⟩ := d
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hord i hi) le)

/-- An honest predecessor and nonempty claims whose set nodes are listed rule out the cover reason. -/
theorem no_cwhy (xs : List (List Bool)) (k W rI Wc nJ cnt m : Nat) (pj qs : List Bool) (ps : Nat -> List Bool)
    (jv : List Bool)
    (hp : Found.Pnp1354.allF jv = true \/
      (Exists fun i => i < nJ /\ Found.Pnp1371.incB (ent xs k (binV pj) W 0 i) jv = true) \/
      (Exists fun i => i < cnt /\ Found.Pnp1371.incB (ent xs k (binV qs) W rI i) jv = true))
    (hc : forall d, d < m -> Exists fun b => Exists fun u => rdL xs k (binV (rA (ps d) jv)) Wc [] = b :: u /\
      (b = true -> memL xs k (binV pj) W 0 nJ u \/ memL xs k (binV qs) W rI cnt u)) :
    Not (Found.Pnp1646.CWhy xs k W rI Wc nJ cnt m pj qs ps jv) := by
  intro hw
  cases hw with
  | inl d =>
    obtain ⟨hz, hJ, hQ⟩ := d
    cases hp with
    | inl a => exact nomatch (a.symm.trans hz)
    | inr p2 =>
      cases p2 with
      | inl a =>
        obtain ⟨i, hi, t⟩ := a
        exact nomatch (t.symm.trans (hJ i hi))
      | inr a =>
        obtain ⟨i, hi, t⟩ := a
        exact nomatch (t.symm.trans (hQ i hi))
  | inr d =>
    obtain ⟨d', hd, w⟩ := d
    obtain ⟨b, u', hb, hm⟩ := hc d' hd
    cases w with
    | inl e =>
      rw [e] at hb
      exact nomatch hb
    | inr e =>
      obtain ⟨u, eu, nA, nB⟩ := e
      rw [eu] at hb
      injection hb with h1 h2
      cases hm h1.symm with
      | inl a => rw [<- h2] at a; exact nA a
      | inr a => rw [<- h2] at a; exact nB a

end Found.Pnp1650

#print axioms Found.Pnp1650.no_iwhy
#print axioms Found.Pnp1650.no_vwhy
#print axioms Found.Pnp1650.no_cwhy
