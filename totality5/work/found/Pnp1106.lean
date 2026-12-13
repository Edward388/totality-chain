/-
  T330 piece 1106. found/Pnp1106 -- the replayed read effect over three strings (route (a)-2, route
  R1: as Pnp901/Pnp1024, the index field is compared with the checked register R; on a match the
  string-number field kf, held in unary in register kr, selects by Pnp1104 which of the strings
  ku0, ku1, ku2 (or kuN for any larger kf) the universal machine reads at the replayed stack S;
  otherwise the block leaves at ok. With kf the string number of the simulated rdx this replays
  reads from the three strings [x, y, z] of a Sigma_2 machine).

  RdEff3At: the test of Pnp894 at o, the three-string read check at its yes exit, a jump to ok at its
  no exit. rdeff3_yesB, rdeff3_noB: the two outcomes with step bounds.
    * RdEff3At, KD; rdeff3_yesB, rdeff3_noB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1104
import found.Pnp1024

namespace Found.Pnp1106

open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp864 (encOut)
open Found.Pnp894 (RegEqAt RD)
open Found.Pnp897 (chkV)
open Found.Pnp900 (SD)
open Found.Pnp1103 (dsel)
open Found.Pnp1104 (RdChk3At rdchk3_run)

structure RdEff3At (q : List IIns) (o f R tmp tm s1 s2 yes no kr S O ku0 ku1 ku2 kuN c0 c1 c2 cN : Nat)
    (eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad : Nat) : Prop where
  re : RegEqAt q o f R tmp tm s1 s2 yes no
  rc : RdChk3At q (yes + 4) kr S O ku0 ku1 ku2 kuN c0 c1 c2 cN eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad
  jn : inthI q (no + 4) = some (.base (.jmp ok))

/-- The register kr is apart from the registers of the test and from S and O. -/
structure KD (kr f R tmp tm s1 s2 S O : Nat) : Prop where
  kf : Nat.beq kr f = false
  kR : Nat.beq kr R = false
  kt : Nat.beq kr tmp = false
  km : Nat.beq kr tm = false
  k1 : Nat.beq kr s1 = false
  k2 : Nat.beq kr s2 = false
  kS : Nat.beq kr S = false
  kO : Nat.beq kr O = false

section
variable (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no kr S O ku0 ku1 ku2 kuN c0 c1 c2 cN : Nat)
  (eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad : Nat)
  (h : RdEff3At q o f R tmp tm s1 s2 yes no kr S O ku0 ku1 ku2 kuN c0 c1 c2 cN
    eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad)

include h in
theorem rdeff3_yesB (D : RD f R tmp tm s1 s2) (E : SD S f R tmp tm s1 s2) (E2 : SD O f R tmp tm s1 s2)
    (K : KD kr f R tmp tm s1 s2 S O) (hSO : Nat.beq S O = false)
    (d0 kf : Nat) (s : List Bool) (ov : Option Bool) (x : Nat -> List Bool) (hf : x f = trs d0) (hR : x R = trs d0)
    (ht : x tmp = []) (hm : x tm = []) (hS : x S = s) (hO : x O = encOut ov) (hk : x kr = trs kf) (S0 : Nat)
    (he : d0 <= S0) (h1 : (x s1).length <= S0) (h2 : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp1018.cRE S0 d0 d0 + 5 /\
      IRuns xs q N o x (chkV ok bad ov (strAt xs (dsel ku0 ku1 ku2 kuN kf) (binV s))) y /\ y S = s /\
      y O = [] /\ y R = trs d0 /\ forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false ->
        Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false -> Nat.beq r O = false ->
        Nat.beq r kr = false -> y r = x r := by
  obtain ⟨N, y1, bN, R1, a1, _, _, _, _, _, k1⟩ :=
    Found.Pnp1018.regeq_yesB xs q o f R tmp tm s1 s2 yes no h.re D d0 S0 x hf hR ht hm he h1 h2
  have yS : y1 S = s := by rw [k1 S E.sf E.sR E.st E.sm E.s1 E.s2]; exact hS
  have yO : y1 O = encOut ov := by rw [k1 O E2.sf E2.sR E2.st E2.sm E2.s1 E2.s2]; exact hO
  have yk : y1 kr = trs kf := by rw [k1 kr K.kf K.kR K.kt K.km K.k1 K.k2]; exact hk
  obtain ⟨N2, y, b2, R2, a2, o2, k2⟩ := rdchk3_run q (yes + 4) kr S O ku0 ku1 ku2 kuN c0 c1 c2 cN
    eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad h.rc xs K.kS K.kO hSO kf ov y1 yk yO
  rw [yS] at R2 a2
  refine ⟨N + N2, y, Nat.add_le_add bN b2, iruns_seq xs q N N2 o (yes + 4) _ x y1 y R1 R2, a2, o2, ?_, ?_⟩
  · rw [k2 R (beq_symm _ _ E2.sR) (beq_symm _ _ K.kR)]; exact a1
  · intro r rf rR rt rm r1 r2 rO rk
    rw [k2 r rO rk]; exact k1 r rf rR rt rm r1 r2

include h in
theorem rdeff3_noB (D : RD f R tmp tm s1 s2) (e d0 : Nat) (ne : e = d0 -> False) (x : Nat -> List Bool)
    (hf : x f = trs e) (hR : x R = trs d0) (ht : x tmp = []) (hm : x tm = []) (S0 : Nat) (he : e <= S0)
    (h1 : (x s1).length <= S0) (h2 : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp1018.cRE S0 e d0 + 2 /\ IRuns xs q N o x ok y /\ y R = trs d0 /\
      forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false -> Nat.beq r tm = false ->
        Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r := by
  obtain ⟨N, y1, bN, R1, a1, _, _, _, _, _, k1⟩ :=
    Found.Pnp1018.regeq_noB xs q o f R tmp tm s1 s2 yes no h.re D e d0 S0 ne x hf hR ht hm he h1 h2
  exact ⟨_, y1, Nat.le_trans (Nat.add_le_add_right bN 1) (Nat.le_succ _),
    iruns_seq xs q N 1 o (no + 4) ok x y1 y1 R1 (irun1_jmp xs q (no + 4) ok h.jn y1), a1, k1⟩

end

end Found.Pnp1106

#print axioms Found.Pnp1106.rdeff3_yesB
#print axioms Found.Pnp1106.rdeff3_noB
