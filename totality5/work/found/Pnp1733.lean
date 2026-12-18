/-
  T330 piece 1733. found/Pnp1733 -- the honest cone refutation passes check (C1) (route (a)-2, PNP_MAP
  note 91 progress 382, completeness step H6y): take the item node list l = predL (coneL pr J j) of the
  bad block j (Pnp1731) and items at Q + i itemL whose block number fields are bitsW W (nthN l i + 1)
  and which meet HonI (hon_allI, Pnp1727). When J is the set of the J list (JRep), block 0 is on J, j is
  off J, pr (w + 1) holds w and every set claim cell of an item node names a node of pr, then the value
  pass reason VWhy is false and no entry of the cover pass has CWhy (c1_hon_cone, from no_vwhy_hon,
  no_cwhy_hon and the cone facts of Pnp1732), which with c1_pass (Pnp1729) leaves only the pass exit.

  c1_hon_cone.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1732
import found.Pnp1729
import found.Pnp1727

namespace Found.Pnp1733

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1438 (itemL)
open Found.Pnp1454 (ent)
open Found.Pnp1650 (HonI)
open Found.Pnp1281 (coneL)
open Found.Pnp1726 (nthN)
open Found.Pnp1731 (predL)
open Found.Pnp1732 (JRep)

theorem c1_hon_cone (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool) (Pg : List IIns) (cf : Nat -> Cfg) (Q : Nat)
    (pj : List Bool) (nJ rI Wc mc : Nat) (cps : Nat -> List Bool)
    (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat)
    (hpr : forall j i, i ∈ pr j -> i < j) (hj : J j = false) (h0 : J 0 = true)
    (hR : JRep xs k pj W nJ J) (hp1 : forall w, w ∈ pr (w + 1)) (hrI : W + rI = itemL W T)
    (hW : forall i, i < (predL (coneL pr J j)).length -> nthN (predL (coneL pr J j)) i + 1 < pw 2 W)
    (H : forall i, i < (predL (coneL pr J j)).length ->
      fN xs k (Q + i * itemL W T) W 0 = bitsW W (nthN (predL (coneL pr J j)) i + 1) /\
      HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg (Q + i * itemL W T) (cf (Q + i * itemL W T)))
    (hCl : forall i, i < (predL (coneL pr J j)).length -> forall d, d < mc -> Exists fun bb => Exists fun u =>
      rdL xs k (binV (rA (cps d) (bitsW W (nthN (predL (coneL pr J j)) i + 1)))) Wc [] = bb :: u /\
      (bb = true -> binV u ∈ pr (nthN (predL (coneL pr J j)) i + 1))) :
    Not (Found.Pnp1642.VWhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg cf (binV pj) nJ Q
      (predL (coneL pr J j)).length) /\
    forall qs : List Bool, binV qs = Q -> forall i, i < (predL (coneL pr J j)).length ->
      Not (Found.Pnp1646.CWhy xs k W rI Wc nJ (predL (coneL pr J j)).length mc pj qs cps (ent xs k Q W rI i)) := by
  refine ⟨?_, ?_⟩
  · apply Found.Pnp1727.no_vwhy_hon xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg cf (binV pj) nJ Q
      (predL (coneL pr J j)) (Found.Pnp1731.inc_predL _ (Found.Pnp1732.cone_pos pr J j hpr hj h0) (Found.Pnp1731.cone_inc pr J j))
      hW H
    intro i hi e he
    exact Found.Pnp1732.cone_hJ xs k pj W nJ pr J j hpr hj h0 hR i hi e he
  · intro qs eq i hi
    have r := Found.Pnp1728.no_cwhy_hon xs k W rI Wc nJ mc pj qs cps (predL (coneL pr J j))
      (fun i' h' => by rw [eq, Found.Pnp1729.ent_fN xs k Q W rI T i' hrI]; exact (H i' h').1) hW
      (fun i' h' => Found.Pnp1732.cone_hP xs k pj W nJ pr J j hpr hj h0 hR hp1 i' h')
      (fun i' h' d hd => by
        obtain ⟨bb, u, eu, hb⟩ := hCl i' h' d hd
        refine ⟨bb, u, eu, fun bt => ?_⟩
        obtain ⟨n1, hi2⟩ := Found.Pnp1732.nth_cone pr J j hpr hj h0 i' h'
        have mem := Found.Pnp1732.nth_mem _ i' hi2
        rw [<- n1] at mem
        exact Found.Pnp1732.cone_hC xs k pj W nJ pr J j hpr hj h0 hR _ mem u (hb bt))
      i hi
    rw [eq] at r
    exact r

end Found.Pnp1733

#print axioms Found.Pnp1733.c1_hon_cone
