/-
  T330 piece 901. found/Pnp901 -- the replayed effect of a read on the checked register (route
  (a)-2, route R1: at the rdx exit the index field is compared with the checked register R; on a
  match the universal machine reads string k at the replayed stack S with its own rdx and compares
  with the logged output, Pnp897; the string number k is a constant of the universal machine, one
  copy of this block for each of the finitely many strings).

  RdEffAt: the test of Pnp894 at o, the read check of Pnp897 at its yes exit (exits ok and bad)
  and a jump to ok at its no exit. On a match the exit is chkV ok bad ov (strAt xs k (binV s))
  with S kept (rdeff_yes); otherwise the exit is ok (rdeff_no).
    * RdEffAt; rdeff_yes, rdeff_no.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp900
import found.Pnp897

namespace Found.Pnp901

open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp864 (encOut)
open Found.Pnp894 (RegEqAt RD regeq_yes regeq_no)
open Found.Pnp897 (RdChkAt chkV rdchk_run)
open Found.Pnp900 (SD)

structure RdEffAt (q : List IIns) (o f R tmp tm s1 s2 yes no k S O eE e0 e1 ok bad : Nat) : Prop where
  re : RegEqAt q o f R tmp tm s1 s2 yes no
  rc : RdChkAt q (yes + 4) k S O eE e0 e1 ok bad
  jn : inthI q (no + 4) = some (.base (.jmp ok))

theorem rdeff_yes (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no k S O eE e0 e1 ok bad : Nat)
    (h : RdEffAt q o f R tmp tm s1 s2 yes no k S O eE e0 e1 ok bad) (D : RD f R tmp tm s1 s2)
    (E : SD S f R tmp tm s1 s2) (E2 : SD O f R tmp tm s1 s2) (hSO : Nat.beq S O = false)
    (d0 : Nat) (s : List Bool) (ov : Option Bool) (x : Nat -> List Bool) (hf : x f = trs d0) (hR : x R = trs d0)
    (ht : x tmp = []) (hm : x tm = []) (hS : x S = s) (hO : x O = encOut ov) :
    Exists fun N => Exists fun y => IRuns xs q N o x (chkV ok bad ov (strAt xs k (binV s))) y /\ y S = s /\
      y O = [] /\ y R = trs d0 /\ forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false ->
        Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false -> Nat.beq r O = false -> y r = x r := by
  obtain ⟨N, y1, R1, a1, _, _, _, _, _, k1⟩ := regeq_yes xs q o f R tmp tm s1 s2 yes no h.re D d0 x hf hR ht hm
  have yS : y1 S = s := by rw [k1 S E.sf E.sR E.st E.sm E.s1 E.s2]; exact hS
  have yO : y1 O = encOut ov := by rw [k1 O E2.sf E2.sR E2.st E2.sm E2.s1 E2.s2]; exact hO
  obtain ⟨y, R2, a2, b2, k2⟩ := rdchk_run xs q (yes + 4) k S O eE e0 e1 ok bad h.rc hSO ov y1 yO
  rw [yS] at R2 a2
  refine ⟨_, y, iruns_seq xs q N 2 o (yes + 4) _ x y1 y R1 R2, a2, b2, ?_, ?_⟩
  · rw [k2 R (beq_symm _ _ E2.sR)]; exact a1
  · intro r rf rR rt rm r1 r2 rO
    rw [k2 r rO]; exact k1 r rf rR rt rm r1 r2

theorem rdeff_no (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no k S O eE e0 e1 ok bad : Nat)
    (h : RdEffAt q o f R tmp tm s1 s2 yes no k S O eE e0 e1 ok bad) (D : RD f R tmp tm s1 s2)
    (e d0 : Nat) (ne : e = d0 -> False) (x : Nat -> List Bool)
    (hf : x f = trs e) (hR : x R = trs d0) (ht : x tmp = []) (hm : x tm = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x ok y /\ y R = trs d0 /\
      forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false -> Nat.beq r tm = false ->
        Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r := by
  obtain ⟨N, y1, R1, a1, _, _, _, _, _, k1⟩ := regeq_no xs q o f R tmp tm s1 s2 yes no h.re D e d0 ne x hf hR ht hm
  exact ⟨_, y1, iruns_seq xs q N 1 o (no + 4) ok x y1 y1 R1 (irun1_jmp xs q (no + 4) ok h.jn y1), a1, k1⟩

end Found.Pnp901

#print axioms Found.Pnp901.rdeff_yes
#print axioms Found.Pnp901.rdeff_no
