/-
  T330 piece 757. found/Pnp757 -- P_RM is contained in P/poly (route (a)-3, step (a3-3): the bridge
  "NP not in P/poly implies P != NP" in the chain's own register-machine form).

  For a program D deciding L in time pe e n (Owf4.DecRM) take R = rB D + 17 (so ProgOK D R,
  Pnp399, Pnp754) and T(n) = pe e n * pe stepE (R n + pe e n), which bounds the simulation time of
  Pnp57 on inputs of length n. The circuit rmC D R e n is the layered circuit of Pnp736 for T(n)
  steps followed by the output wire of Pnp745; it depends only on n. Its output wire carries
  outBit (y 16) = L x on every input x of length n (Pnp748.rm_out), and its size is at most
  pe (szE D R e) n, a polynomial (Pnp751, Pnp742). Hence every L in P_RM is in P/poly (p_rm_ppoly),
  and so a language in NP_RM outside P/poly separates NP_RM from P_RM (np_not_ppoly).
    * TE, rmG, rmC, szE; pe_TE, size_rmC, out_rmC, p_rm_ppoly, np_not_ppoly, np_sep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp754
import found.Pnp399

namespace Found.Pnp757

open Found.Pnp3 (PE pe comp pe_comp pe_mono)
open Found.Pnp7 (nthd)
open Found.Pnp20 (Ins)
open Found.Pnp314 (FmV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC evalC_app sizeC InPpoly)
open Found.Pnp191 (asg)
open Found.Pnp43 (K rule)
open Found.Pnp54 (regSz stepE)
open Found.Pnp56 (mach code)
open Found.Pnp57 (ProgOK)
open Found.Pnp715 (genC)
open Found.Pnp727 (inF)
open Found.Pnp730 (shF)
open Found.Pnp733 (machF)
open Found.Pnp736 (Wc)
open Found.Pnp742 (topF gates_topF)
open Found.Pnp745 (ixT nO)
open Found.Pnp748 (rm_out)
open Found.Pnp751 (PB size_gen sizeC_app one_wire)
open Found.Pnp754 (regok_prog regSz_inpR gates_shF gates_inF accC_congr asg_nthd len_evalC)
open Found.Owf4 (outBit DecRM InPrm InNPrm)

/-- The time bound pe e n * pe stepE (R n + pe e n). -/
def TE (R : Nat) (e : PE) : PE := .mul e (comp stepE (.add (.mul (.c R) .x) e))

theorem pe_TE (R : Nat) (e : PE) (n : Nat) : pe (TE R e) n = pe e n * pe stepE (R * n + pe e n) := by
  show pe e n * pe (comp stepE (.add (.mul (.c R) .x) e)) n = _
  rw [pe_comp]
  rfl

/-- The layered part of the circuit for inputs of length n. -/
def rmG (D : List Ins) (R : Nat) (e : PE) (n : Nat) : Circ :=
  genC (shF (machF (mach D R D.length)) (code D.length 0) (pe (TE R e) n + 1)
      (inF (machF (mach D R D.length)) R (code D.length 0) n))
    (rule (machF (mach D R D.length))) (K (machF (mach D R D.length))) (Wc (pe (TE R e) n) n) (pe (TE R e) n)

/-- The whole circuit: the layered part and the output wire. -/
def rmC (D : List Ins) (R : Nat) (e : PE) (n : Nat) : Circ :=
  rmG D R e n ++ [topF (ixT (machF (mach D R D.length)) (Wc (pe (TE R e) n) n) (pe (TE R e) n))
    ((mach D R D.length).m + 17 + 2) ((mach D R D.length).m + (16 + R + 1) + 2) (pe (TE R e) n + 1 + 1)
    (nO (pe (TE R e) n) n)]

/-- The size bound as a polynomial expression. -/
def szE (D : List Ins) (R : Nat) (e : PE) : PE :=
  .add (.add (.mul (.add (.add (.add (TE R e) (.c 1)) (.add (.add (.add (TE R e) (.c 1)) .x) (.c 1))) (.c 1))
      (.c (K (machF (mach D R D.length)))))
    (.mul (TE R e) (.mul (.add (.add (.add (TE R e) (.c 1)) (.add (.add (.add (TE R e) (.c 1)) .x) (.c 1))) (.c 1))
      (.c (K (machF (mach D R D.length)) * PB (K (machF (mach D R D.length))))))))
    (.add (.mul (.c 3) (.add (.add (TE R e) (.c 1)) .x)) (.c 1))

theorem size_rmC (D : List Ins) (R : Nat) (e : PE) (n : Nat) : sizeC (rmC D R e n) <= pe (szE D R e) n := by
  show sizeC (rmG D R e n ++ [_]) <= _
  rw [sizeC_app, one_wire]
  refine Nat.add_le_add (size_gen _ (gates_shF _ _ _ (gates_inF _ R _ n) _) _ _ _ _) ?_
  exact Nat.add_le_add_right (gates_topF _ _ _ _ _) 1

theorem out_rmC (D : List Ins) (R : Nat) (hok : ProgOK D R) (hR : 16 < R) (e : PE) (L : List Bool -> Bool)
    (hd : DecRM D e L) (x : List Bool) :
    rdW (evalC (asg x) (rmC D R e x.length)) (rmG D R e x.length).length = L x := by
  obtain ⟨N, y, hN, hrun, _, hout⟩ := hd x
  have hT : N * pe stepE (regSz (Found.Pnp59.inpR x) R + N) <= pe (TE R e) x.length := by
    rw [pe_TE]
    exact Nat.mul_le_mul hN (pe_mono _ _ (Nat.add_le_add (regSz_inpR x R) hN) stepE)
  have e1 : evalC (asg x) (rmC D R e x.length) = evalC (nthd x) (rmC D R e x.length) :=
    accC_congr _ _ (asg_nthd x) [] _
  rw [e1, <- hout]
  show rdW (evalC (nthd x) (rmG D R e x.length ++ [_])) _ = _
  rw [evalC_app, <- len_evalC (nthd x) (rmG D R e x.length)]
  exact rm_out D R hok hR x N y hrun (pe (TE R e) x.length) hT

/-- Every language decided by a register program in polynomial time has polynomial-size circuits. -/
theorem p_rm_ppoly (L : List Bool -> Bool) (h : InPrm L) : InPpoly L := by
  obtain ⟨D, e, hd⟩ := h
  have hok : ProgOK D (Found.Pnp399.rB D + 17) := regok_prog D _ (Found.Pnp399.rB_ok D)
  have hR : 16 < Found.Pnp399.rB D + 17 := Nat.lt_of_lt_of_le (Nat.lt_succ_self 16) (Nat.le_add_left 17 _)
  refine ⟨szE D (Found.Pnp399.rB D + 17) e, fun n => ⟨rmC D (Found.Pnp399.rB D + 17) e n,
    (rmG D (Found.Pnp399.rB D + 17) e n).length, size_rmC D _ e n, fun x hx => ?_⟩⟩
  subst hx
  exact out_rmC D _ hok hR e L hd x

/-- A language in NP_RM without polynomial-size circuits is not in P_RM. -/
theorem np_not_ppoly (L : List Bool -> Bool) (hn : Not (InPpoly L)) : Not (InPrm L) :=
  fun hp => hn (p_rm_ppoly L hp)

/-- If some language of NP_RM has no polynomial-size circuits, then NP_RM is not contained in P_RM. -/
theorem np_sep (h : Exists fun L => InNPrm L /\ Not (InPpoly L)) : Not (forall L, InNPrm L -> InPrm L) :=
  fun hall => match h with
    | ⟨L, hnp, hn⟩ => hn (p_rm_ppoly L (hall L hnp))

end Found.Pnp757

#print axioms Found.Pnp757.pe_TE
#print axioms Found.Pnp757.size_rmC
#print axioms Found.Pnp757.out_rmC
#print axioms Found.Pnp757.p_rm_ppoly
#print axioms Found.Pnp757.np_not_ppoly
#print axioms Found.Pnp757.np_sep
