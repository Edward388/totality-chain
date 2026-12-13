/-
  T330 piece 1027. found/Pnp1027 -- fetch and replay of one record within a step bound (route
  (a)-2, route R1, the time count (viii): the fetch of Pnp876 takes at most
  |x i| + 7 |p1| + costP p1 + 34 steps less 6 ones of the new position, and the kind dispatch
  takes at most 9 + 6 ones of that position + costF (flds ins) + cRE S0 S0 d0 + 5 (Pnp1025), so the
  replay core of Pnp924 has the sum as its bound).

  fin2: the sum. passcore_runB: passcore_run with the bound.
    * e8, fin2, passcore_runB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp924
import found.Pnp1025

namespace Found.Pnp1027


open Found.Pnp774 (IIns binV)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp825 (effStep effOf)
open Found.Pnp831 (beq_symm)
open Found.Pnp844 (hdrB flds encI_split)
open Found.Pnp852 (Regs)
open Found.Pnp864 (encOut)
open Found.Pnp876 (FTAt ft_run encP_app)
open Found.Pnp879 (Avoid)
open Found.Pnp919 (PR)
open Found.Pnp921 (PR5)
open Found.Pnp922 (EffKindAt resX KeepW effkind_run)

open Found.Pnp843 (costF)
open Found.Pnp924 (PassCoreAt)
open Found.Pnp1018 (cRE)
open Found.Pnp1025 (eF)

theorem e8 (N1 a b c r : Nat) : N1 + (a + b + c + r) = N1 + b + a + c + r := by lib_nat

theorem fin2 (N1 N2 o' F c r : Nat) (h1 : N1 + 6 * o' <= F) (h2 : N2 <= 9 + 6 * o' + c + r) :
    N1 + N2 <= F + 9 + c + r := by
  refine Nat.le_trans (Nat.add_le_add_left h2 N1) ?_
  rw [e8]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h1 9) c) r

theorem passcore_runB (xs : List (List Bool)) (q : List IIns)
    (o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (cs : Nat -> Nat) (R tmp s1 s2 S O ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N : Nat)
    (h : PassCoreAt q o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs
      R tmp s1 s2 S O ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N)
    (RF : Regs i c t a cnt tm) (P : PR i t cs R tmp tm s1 s2 S O) (P5 : PR5 i t cs R tmp tm s1 s2 S O)
    (aR : Avoid R [i, c, t, a, cnt, tm]) (aT : Avoid tmp [i, c, t, a, cnt, tm]) (aS : Avoid S [i, c, t, a, cnt, tm])
    (aO : Avoid O [i, c, t, a, cnt, tm]) (aC : forall m, m < 5 -> Avoid (cs m) [i, c, t, a, cnt, tm])
    (p1 p2 : List IIns) (ins : IIns) (sP s : List Bool) (ov : Option Bool) (d0 : Nat)
    (hk : nthS xs k = some (encP (p1 ++ ins :: p2) sP)) (x : Nat -> List Bool) (ht : x t = [])
    (ha : x a = trs p1.length) (hn : x cnt = []) (hm : x tm = []) (hz : forall m, m < 5 -> x (cs m) = [])
    (hR : x R = trs d0) (htp : x tmp = []) (hS : x S = s) (hO : x O = encOut ov)
    (a1' : Avoid s1 [i, c, t, a, cnt, tm]) (a2' : Avoid s2 [i, c, t, a, cnt, tm]) (S0 : Nat) (he : eF ins <= S0)
    (h1' : (x s1).length <= S0) (h2' : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= (x i).length + 7 * p1.length + Found.Pnp847.costP p1 + 34 + 9 +
      costF (flds ins) + (cRE S0 S0 d0 + 5) /\ IRuns xs q N o x (resX xs ku0 ku1 ku2 kuN ok bad ov s d0 ins) y /\
      y S = effStep d0 s (effOf (some ins)) /\ y R = trs d0 /\
      forall r, Avoid r [i, c, t, a, cnt, tm] -> KeepW i t cs tmp tm s1 s2 S O r -> Nat.beq r R = false -> y r = x r := by
  obtain ⟨N1, y1, bN1, R1, i1, a1, n1, m1, t1, k1⟩ :=
    ft_run xs q o k i c t a cnt tm E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT h.ft RF p1 p2 ins sP hk x ht ha hn hm
  have kk1 : forall r, Avoid r [i, c, t, a, cnt, tm] -> y1 r = x r := fun r hr =>
    k1 r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1
  obtain ⟨cd, hc, hl⟩ := encP_app (ins :: p2) sP p1
  have hk2 : nthS xs k = some ((cd ++ true :: hdrB ins) ++ Found.Pnp843.unAs (flds ins) (encP p2 sP)) := by
    rw [hk, hc]
    show some (cd ++ true :: Found.Pnp822.encI ins (encP p2 sP)) = _
    rw [encI_split, Found.Owf140.app_assoc']
    rfl
  obtain ⟨N2, y, bN2, R2, yS, yR, yk⟩ := Found.Pnp1025.effkind_runB xs q k i t cs R tmp tm s1 s2 S O Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N h.ek P P5 ins cd (encP p2 sP) s ov d0 hk2 y1
    (by rw [i1, hl]) t1 (fun m hm => by rw [kk1 (cs m) (aC m hm)]; exact hz m hm)
    (by rw [kk1 R aR]; exact hR) (by rw [kk1 tmp aT]; exact htp) m1 (by rw [kk1 S aS]; exact hS)
    (by rw [kk1 O aO]; exact hO) S0 he (by rw [kk1 s1 a1']; exact h1') (by rw [kk1 s2 a2']; exact h2')
  exact ⟨N1 + N2, y, fin2 _ _ _ _ _ _ bN1 bN2, iruns_seq xs q N1 N2 o _ _ x y1 y R1 R2, yS, yR, fun r ha' hw hr => by
    rw [yk r hw hr]; exact kk1 r ha'⟩

end Found.Pnp1027

#print axioms Found.Pnp1027.e8
#print axioms Found.Pnp1027.fin2
#print axioms Found.Pnp1027.passcore_runB
