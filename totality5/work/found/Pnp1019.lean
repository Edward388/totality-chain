/-
  T330 piece 1019. found/Pnp1019 -- the push and pop effects within a step bound (route (a)-2,
  route R1, the time count (viii): the push effect and the pop effect of Pnp900 run the
  register-number test of Pnp1018 and at most two more instructions, so they take at most
  cRE S0 e d0 + 2 steps).

  pusheff_runB, popeff_yesB, popeff_noB: pusheff_run, popeff_yes, popeff_no of Pnp900 with the bound.
    * pusheff_runB, popeff_yesB, popeff_noB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp900
import found.Pnp1018

namespace Found.Pnp1019

open Found.Pnp20 (upd upd_same upd_other selR)
open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (tl)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp864 (encOut)
open Found.Pnp894 (RegEqAt RD)
open Found.Pnp895 (PopChkAt chkL popchk_run)
open Found.Pnp900 (PushEffAt SD PopEffAt)

theorem pusheff_runB (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no S d : Nat) (b : Bool)
    (h : PushEffAt q o f R tmp tm s1 s2 yes no S d b) (D : RD f R tmp tm s1 s2) (E : SD S f R tmp tm s1 s2)
    (e d0 : Nat) (s : List Bool) (x : Nat -> List Bool) (hf : x f = trs e) (hR : x R = trs d0) (ht : x tmp = [])
    (hm : x tm = []) (hS : x S = s) (S0 : Nat) (he : e <= S0) (h1 : (x s1).length <= S0) (h2 : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp1018.cRE S0 e d0 + 2 /\ IRuns xs q N o x d y /\ y S = selR (Nat.beq e d0) (b :: s) s /\
      y R = trs d0 /\ y f = [] /\ y tmp = [] /\ y tm = [] /\ y s1 = [] /\ y s2 = [] /\
      forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false -> Nat.beq r tm = false ->
        Nat.beq r s1 = false -> Nat.beq r s2 = false -> Nat.beq r S = false -> y r = x r := by
  cases eb : Nat.beq e d0 with
  | true =>
    have ed : e = d0 := Nat.eq_of_beq_eq_true eb
    rw [ed] at hf he
    obtain ⟨N, y1, bN, R1, a1, b1, c1, d1, e1, f1, k1⟩ := Found.Pnp1018.regeq_yesB xs q o f R tmp tm s1 s2 yes no h.re D d0 S0 x hf hR ht hm he h1 h2
    have R2 := irun1_push xs q (yes + 4) S b h.pu y1
    have R3 := irun1_jmp xs q (yes + 5) d h.jy (upd y1 S (b :: y1 S))
    have yS : y1 S = s := by rw [k1 S E.sf E.sR E.st E.sm E.s1 E.s2]; exact hS
    have kS : forall r, Nat.beq r S = false -> upd y1 S (b :: y1 S) r = y1 r := fun r hr => upd_other _ S r _ hr
    refine ⟨_, _, by rw [ed]; exact Nat.add_le_add_right bN 2, iruns_seq xs q _ 1 o (yes + 5) d x _ _ (iruns_seq xs q N 1 o (yes + 4) (yes + 5) x y1 _ R1 R2) R3,
      by rw [upd_same, yS]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kS R (beq_symm _ _ E.sR)]; exact a1
    · rw [kS f (beq_symm _ _ E.sf)]; exact b1
    · rw [kS tmp (beq_symm _ _ E.st)]; exact c1
    · rw [kS tm (beq_symm _ _ E.sm)]; exact d1
    · rw [kS s1 (beq_symm _ _ E.s1)]; exact e1
    · rw [kS s2 (beq_symm _ _ E.s2)]; exact f1
    · intro r rf rR rt rm r1 r2 rS
      rw [kS r rS]; exact k1 r rf rR rt rm r1 r2
  | false =>
    have ne : e = d0 -> False := fun he => by rw [he, Found.Pnp10.beq_refl] at eb; cases eb
    obtain ⟨N, y1, bN, R1, a1, b1, c1, d1, e1, f1, k1⟩ := Found.Pnp1018.regeq_noB xs q o f R tmp tm s1 s2 yes no h.re D e d0 S0 ne x hf hR ht hm he h1 h2
    have R3 := irun1_jmp xs q (no + 4) d h.jn y1
    refine ⟨_, y1, Nat.le_trans (Nat.add_le_add_right bN 1) (Nat.le_succ _), iruns_seq xs q N 1 o (no + 4) d x y1 y1 R1 R3,
      by rw [k1 S E.sf E.sR E.st E.sm E.s1 E.s2]; exact hS, a1, b1, c1, d1, e1, f1,
      fun r rf rR rt rm r1 r2 _ => k1 r rf rR rt rm r1 r2⟩

theorem popeff_yesB (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no S O eE e0 e1 ok bad : Nat)
    (h : PopEffAt q o f R tmp tm s1 s2 yes no S O eE e0 e1 ok bad) (D : RD f R tmp tm s1 s2)
    (E : SD S f R tmp tm s1 s2) (E2 : SD O f R tmp tm s1 s2) (hSO : Nat.beq S O = false)
    (d0 : Nat) (s : List Bool) (ov : Option Bool) (x : Nat -> List Bool) (hf : x f = trs d0) (hR : x R = trs d0)
    (ht : x tmp = []) (hm : x tm = []) (hS : x S = s) (hO : x O = encOut ov) (S0 : Nat) (he : d0 <= S0)
    (h1 : (x s1).length <= S0) (h2 : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp1018.cRE S0 d0 d0 + 2 /\ IRuns xs q N o x (chkL ok bad ov s) y /\ y S = tl s /\ y O = [] /\
      y R = trs d0 /\ forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false ->
        Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false -> Nat.beq r S = false ->
        Nat.beq r O = false -> y r = x r := by
  obtain ⟨N, y1, bN, R1, a1, _, _, _, _, _, k1⟩ := Found.Pnp1018.regeq_yesB xs q o f R tmp tm s1 s2 yes no h.re D d0 S0 x hf hR ht hm he h1 h2
  have yS : y1 S = s := by rw [k1 S E.sf E.sR E.st E.sm E.s1 E.s2]; exact hS
  have yO : y1 O = encOut ov := by rw [k1 O E2.sf E2.sR E2.st E2.sm E2.s1 E2.s2]; exact hO
  obtain ⟨y, R2, a2, b2, k2⟩ := popchk_run xs q (yes + 4) S O eE e0 e1 ok bad h.pc hSO s ov y1 yS yO
  refine ⟨_, y, Nat.add_le_add_right bN 2, iruns_seq xs q N 2 o (yes + 4) _ x y1 y R1 R2, a2, b2, ?_, ?_⟩
  · rw [k2 R (beq_symm _ _ E.sR) (beq_symm _ _ E2.sR)]; exact a1
  · intro r rf rR rt rm r1 r2 rS rO
    rw [k2 r rS rO]; exact k1 r rf rR rt rm r1 r2

theorem popeff_noB (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no S O eE e0 e1 ok bad : Nat)
    (h : PopEffAt q o f R tmp tm s1 s2 yes no S O eE e0 e1 ok bad) (D : RD f R tmp tm s1 s2)
    (E : SD S f R tmp tm s1 s2) (e d0 : Nat) (ne : e = d0 -> False) (s : List Bool) (x : Nat -> List Bool)
    (hf : x f = trs e) (hR : x R = trs d0) (ht : x tmp = []) (hm : x tm = []) (hS : x S = s) (S0 : Nat) (he : e <= S0)
    (h1 : (x s1).length <= S0) (h2 : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp1018.cRE S0 e d0 + 2 /\ IRuns xs q N o x ok y /\ y S = s /\ y R = trs d0 /\
      forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false -> Nat.beq r tm = false ->
        Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r := by
  obtain ⟨N, y1, bN, R1, a1, _, _, _, _, _, k1⟩ := Found.Pnp1018.regeq_noB xs q o f R tmp tm s1 s2 yes no h.re D e d0 S0 ne x hf hR ht hm he h1 h2
  have R3 := irun1_jmp xs q (no + 4) ok h.jn y1
  exact ⟨_, y1, Nat.le_trans (Nat.add_le_add_right bN 1) (Nat.le_succ _), iruns_seq xs q N 1 o (no + 4) ok x y1 y1 R1 R3,
    by rw [k1 S E.sf E.sR E.st E.sm E.s1 E.s2]; exact hS, a1, k1⟩

end Found.Pnp1019

#print axioms Found.Pnp1019.pusheff_runB
#print axioms Found.Pnp1019.popeff_yesB
#print axioms Found.Pnp1019.popeff_noB
