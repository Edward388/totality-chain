/-
  T330 piece 1881. found/Pnp1881 -- the table fact moves between witness strings (route (a)-2, PNP_MAP
  note 91 progress 544, completeness step H9d1e25-8w): the table fact TFH (Pnp1877) of a node reads
  the input list only through table reads at the pc table ps, the predecessor table psPd, the claim
  tables psC, C0, C1 and the own-cell tables Ps; its other parts speak about the run on the
  witness-free list xs0. When two input lists agree on the witness string below Y and every table
  pointer used is below Y in the sense of Bd (Pnp1880), TFH on one list gives TFH on the other
  (tfh_agr). So the table facts of the nodes below a goal block, obtained from the goal checks of
  other witness strings, hold on the witness string of the goal block.

  tfh_agr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1880

namespace Found.Pnp1881

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1880 (AgB Bd)

theorem tfh_agr (xs xs' : List (List Bool)) (k Y : Nat) (hA : AgB xs xs' k Y)
    (xs0 : List (List Bool)) (h s T K : Nat) (C0 C1 Ps psC : Nat -> List Bool) (cw : Cfg) (m b : Nat)
    (ps psPd : List Bool) (Pg : List IIns) (sk : Nat -> List (Prod Nat Nat)) (v : Nat)
    (hTK : T <= K)
    (hP : forall r, r < K -> Bd Y (2 * (h + 1)) (Ps r))
    (hC0 : forall r, r < K -> Bd Y (2 * (h + 1)) (C0 r))
    (hC1 : forall i, i < T -> Bd Y (2 * (h + 1)) (C1 i))
    (hpc : forall i e, i < T -> e < 2 -> Bd Y (2 * (h + 1)) (psC (2 * i + e)))
    (hps : Bd Y (2 * (h + 1)) ps) (hpd : Bd Y (2 * (h + 1)) psPd)
    (hT : Found.Pnp1877.TFH xs xs0 h k s T K C0 C1 Ps psC cw m b ps psPd Pg sk v) :
    Found.Pnp1877.TFH xs' xs0 h k s T K C0 C1 Ps psC cw m b ps psPd Pg sk v := by
  have hj : (Found.Pnp1385.bitsW (2 * (h + 1)) v).length <= 2 * (h + 1) :=
    Nat.le_of_eq (Found.Pnp1385.len_bitsW _ v)
  have e0 : 0 < 2 := Nat.zero_lt_succ 1
  have e1 : 1 < 2 := Nat.lt_succ_self 1
  obtain ⟨hr, h2⟩ := hT
  refine ⟨?_, fun h1 => ?_⟩
  · rw [<- Found.Pnp1880.tv_agr xs xs' k Y hA (2 * (h + 1)) K Ps ps sk hP hps v]
    exact hr
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h2 h1
    refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi w' => ?_, fun i hi w' => ?_, fun i hi => ?_, a7, ?_⟩
    · rw [<- Found.Pnp1880.rdA_agr xs xs' k Y hA _ psPd _ hj hpd []]
      exact a1
    · rw [<- Found.Pnp1880.rdA_agr xs xs' k Y hA _ _ _ hj (hpc i 0 hi e0) []]
      exact a2 i hi
    · rw [<- Found.Pnp1880.rdA_agr xs xs' k Y hA _ _ _ hj (hpc i 1 hi e1) []]
      exact a3 i hi
    · rw [<- Found.Pnp1880.cof_agr xs xs' k Y hA (2 * (h + 1)) psC v i 0 (hpc i 0 hi e0)]
      exact a4 i hi w'
    · rw [<- Found.Pnp1880.cof_agr xs xs' k Y hA (2 * (h + 1)) psC v i 1 (hpc i 1 hi e1)]
      exact a5 i hi w'
    · rw [<- Found.Pnp1880.okRC_agr xs xs' k Y hA _ _ _ _ _ hj (hC0 i (Nat.lt_of_lt_of_le hi hTK)) (hC1 i hi)
        (hP i (Nat.lt_of_lt_of_le hi hTK))]
      exact a6 i hi
    · exact Found.Pnp1880.tabH_agr xs xs' k Y hA _ K C0 Ps _ hj hC0 hP m xs0 Pg b s cw v a8

end Found.Pnp1881

#print axioms Found.Pnp1881.tfh_agr
