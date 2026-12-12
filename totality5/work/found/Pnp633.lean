/-
  T330 piece 633. found/Pnp633 -- the base counts of the counting algorithm on the register
  machine (route W, algorithmic side: Pnp632.search_rm at the leaves of the depth reduction).

  At a leaf with a CNF C (Pnp522.cntN) the count is one search on nrmF (R ++ C) from the empty
  assignment with fuel n + 1; at a leaf with a DNF D it is the difference of two searches. With
  the variable bound and a clause width w of the normalized CNFs, the program of search_rm returns
  these counts in binary, with K + 1 <= 2 costN rounds for a CNF leaf (base_cnf_rm) and
  (K1 + 1) + (K2 + 1) <= 2 costN rounds in all for a DNF leaf (base_dnf_rm): the rounds are bounded
  by the work of Pnp526.costN, which Pnp603 and Pnp606 bound in the whole algorithm.
    * Nn;
    * vb_allB, mem_allF, mem_wd, ld, base_cnf_rm, base_dnf_rm.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp632
import found.Pnp608

namespace Found.Pnp633

open Found.RootComp (Lit Clause CNF)
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf4 (resRM)
open Found.Owf127 (maxR)
open Found.Pnp328 (VB)
open Found.Pnp337 (DNF negD)
open Found.Pnp383 (LC)
open Found.Pnp521 (nrmF)
open Found.Pnp522 (cntN)
open Found.Pnp526 (costN)
open Found.Pnp611 (val)
open Found.Pnp613 (IterW itTW)
open Found.Pnp614 (cF)
open Found.Pnp619 (AllB)
open Found.Pnp620 (AllF)
open Found.Pnp628 (stS)
open Found.Pnp630 (WdF)
open Found.Pnp632 (Nb z0 search_rm)

theorem vb_allB (n : Nat) : forall C : Clause, VB n C -> AllB n C
  | [], _ => True.intro
  | l :: C, h => ⟨h l (List.Mem.head _), vb_allB n C (fun l' hl' => h l' (List.Mem.tail _ hl'))⟩

theorem mem_allF (n : Nat) : forall F : CNF, (forall c, c ∈ F -> VB n c) -> AllF n F
  | [], _ => True.intro
  | C :: F, h => ⟨vb_allB n C (h C (List.Mem.head _)), mem_allF n F (fun c hc => h c (List.Mem.tail _ hc))⟩

theorem mem_wd (w : Nat) : forall F : CNF, (forall c, c ∈ F -> c.length <= w) -> WdF w F
  | [], _ => True.intro
  | C :: F, h => ⟨h C (List.Mem.head _), mem_wd w F (fun c hc => h c (List.Mem.tail _ hc))⟩

theorem ld (a b : Nat) : 2 * (a + b) = 2 * a + 2 * b := by lib_nat

/-- The state bound of a search over n variables with fuel n + 1 on F. -/
def Nn (n w : Nat) (F : CNF) : Nat :=
  Nb (w * (n + 1) + n + 1) ((n + 1 + 1) * w * (2 * (n + 1 + (n + 1) + 2 + (n + n)) + 2)) (cF F).length

/-- A CNF leaf on the register machine. -/
theorem base_cnf_rm : Exists fun Q : PE => Exists fun I : List Found.Pnp20.Ins =>
    forall (n : Nat) (R C : CNF) (w : Nat), (forall c, c ∈ nrmF (R ++ C) -> VB n c) -> 1 <= w ->
      (forall c, c ∈ nrmF (R ++ C) -> c.length <= w) ->
      Exists fun K => Exists fun a => K + 1 <= 2 * costN n R (.cnf C) /\ val a = cntN n R (.cnf C) /\
        forall T, itTW (Nn n w (nrmF (R ++ C))) K (z0 (nrmF (R ++ C)) n (n + 1) (fun _ => none)).length
            (Nn n w (nrmF (R ++ C)) + pe Q (Nn n w (nrmF (R ++ C)))) (Found.Pnp36.ecost Q (Nn n w (nrmF (R ++ C))))
            (Found.Owf215.itB (Nn n w (nrmF (R ++ C))) (pe Q (Nn n w (nrmF (R ++ C))))
              (Nn n w (nrmF (R ++ C)) + pe Q (Nn n w (nrmF (R ++ C)))) (maxR I + 17)) <= T ->
          resRM (IterW Q I) T (enc (tr (Nn n w (nrmF (R ++ C)))) (enc (tr 0) (z0 (nrmF (R ++ C)) n (n + 1) (fun _ => none)))) =
            some (stS n a [] (nrmF (R ++ C))) := by
  have ⟨Q, I, h⟩ := search_rm
  refine ⟨Q, I, ?_⟩
  intro n R C w hV hw hW
  exact h (nrmF (R ++ C)) n w (n + 1) (fun _ => none) (mem_allF n _ hV) hw (mem_wd w _ hW)

/-- A DNF leaf: two runs, their rounds within 2 costN, the difference of their counts is cntN. -/
theorem base_dnf_rm : Exists fun Q : PE => Exists fun I : List Found.Pnp20.Ins =>
    forall (n : Nat) (R : CNF) (D : DNF) (w : Nat), 1 <= w ->
      (forall c, c ∈ nrmF R -> VB n c) -> (forall c, c ∈ nrmF R -> c.length <= w) ->
      (forall c, c ∈ nrmF (R ++ negD D) -> VB n c) -> (forall c, c ∈ nrmF (R ++ negD D) -> c.length <= w) ->
      Exists fun K1 => Exists fun a1 => Exists fun K2 => Exists fun a2 =>
        (K1 + 1) + (K2 + 1) <= 2 * costN n R (.dnf D) /\ val a1 - val a2 = cntN n R (.dnf D) /\
        (forall T, itTW (Nn n w (nrmF R)) K1 (z0 (nrmF R) n (n + 1) (fun _ => none)).length
            (Nn n w (nrmF R) + pe Q (Nn n w (nrmF R))) (Found.Pnp36.ecost Q (Nn n w (nrmF R)))
            (Found.Owf215.itB (Nn n w (nrmF R)) (pe Q (Nn n w (nrmF R)))
              (Nn n w (nrmF R) + pe Q (Nn n w (nrmF R))) (maxR I + 17)) <= T ->
          resRM (IterW Q I) T (enc (tr (Nn n w (nrmF R))) (enc (tr 0) (z0 (nrmF R) n (n + 1) (fun _ => none)))) =
            some (stS n a1 [] (nrmF R))) /\
        (forall T, itTW (Nn n w (nrmF (R ++ negD D))) K2 (z0 (nrmF (R ++ negD D)) n (n + 1) (fun _ => none)).length
            (Nn n w (nrmF (R ++ negD D)) + pe Q (Nn n w (nrmF (R ++ negD D)))) (Found.Pnp36.ecost Q (Nn n w (nrmF (R ++ negD D))))
            (Found.Owf215.itB (Nn n w (nrmF (R ++ negD D))) (pe Q (Nn n w (nrmF (R ++ negD D))))
              (Nn n w (nrmF (R ++ negD D)) + pe Q (Nn n w (nrmF (R ++ negD D)))) (maxR I + 17)) <= T ->
          resRM (IterW Q I) T (enc (tr (Nn n w (nrmF (R ++ negD D)))) (enc (tr 0) (z0 (nrmF (R ++ negD D)) n (n + 1) (fun _ => none)))) =
            some (stS n a2 [] (nrmF (R ++ negD D)))) := by
  have ⟨Q, I, h⟩ := search_rm
  refine ⟨Q, I, ?_⟩
  intro n R D w hw hV1 hW1 hV2 hW2
  have ⟨K1, a1, k1, v1, r1⟩ := h (nrmF R) n w (n + 1) (fun _ => none) (mem_allF n _ hV1) hw (mem_wd w _ hW1)
  have ⟨K2, a2, k2, v2, r2⟩ := h (nrmF (R ++ negD D)) n w (n + 1) (fun _ => none) (mem_allF n _ hV2) hw (mem_wd w _ hW2)
  refine ⟨K1, a1, K2, a2, ?_, ?_, r1, r2⟩
  · have e : 2 * costN n R (.dnf D) = 2 * Found.Pnp327.lv (nrmF R) (n + 1) (fun _ => none) +
        2 * Found.Pnp327.lv (nrmF (R ++ negD D)) (n + 1) (fun _ => none) := ld _ _
    rw [e]
    exact Nat.add_le_add k1 k2
  · show val a1 - val a2 = Found.Pnp335.count (nrmF R) n (n + 1) (fun _ => none) -
      Found.Pnp335.count (nrmF (R ++ negD D)) n (n + 1) (fun _ => none)
    rw [v1, v2]

end Found.Pnp633

#print axioms Found.Pnp633.vb_allB
#print axioms Found.Pnp633.mem_allF
#print axioms Found.Pnp633.mem_wd
#print axioms Found.Pnp633.ld
#print axioms Found.Pnp633.base_cnf_rm
#print axioms Found.Pnp633.base_dnf_rm
