/-
  T330 piece 1067. found/Pnp1067 -- the head rejects within a step bound (route (a)-2, route R1,
  the time count (viii): the comparison of Pnp840 on unequal values e and d takes at most
  5 d + 3 steps, so the rejecting head of Pnp886 (the record read of Pnp870, at most
  20 pc + 15 m + 28 steps plus 6 ones of the old position, then the comparison with the pc) takes
  at most 25 pc + 15 m + 31 steps plus 6 ones of the old position).

  eq_neB, head_noB: eq_ne and head_no with the bounds. no_arith: the sum.
    * no_arith, eq_neB, head_noB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp886

namespace Found.Pnp1067

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp834 (Dist)
open Found.Pnp840 (EqAt eq_gt eq_lt)
open Found.Pnp870 (readR_run)
open Found.Pnp879 (Avoid HeadAt)

theorem no_arith (N1 N2 a o P M : Nat) (h1 : N1 + 6 * a <= 20 * P + 15 * M + 28 + 6 * o) (h2 : N2 <= 5 * P + 3) :
    N1 + N2 <= 25 * P + 15 * M + 31 + 6 * o := by
  have e : 25 * P + 15 * M + 31 + 6 * o = (20 * P + 15 * M + 28 + 6 * o) + (5 * P + 3) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.le_trans (Nat.le_add_right N1 _) h1) h2

theorem eq_neB (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 yes no : Nat) (h : EqAt q o c W s1 s2 yes no)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false)
    (e d : Nat) (hne : e = d -> False) (x : Nat -> List Bool) (hc : x c = trs e) (hW : x W = trs d) :
    Exists fun N => Exists fun y => N <= 5 * d + 3 /\ IRuns xs q N o x no y := by
  cases Nat.lt_or_ge e d with
  | inl lt =>
    obtain ⟨k, hk⟩ := Found.Pnp765.le_ex (e + 1) d lt
    have e2 : d = e + (k + 1) := by rw [hk, Nat.add_assoc, Nat.add_comm 1 k]
    rw [e2] at hW
    obtain ⟨y, R, _⟩ := eq_gt xs q o c W s1 s2 yes no h hcW hc1 hc2 hW1 hW2 h12 e k x hc hW
    exact ⟨_, y, Nat.le_trans (Nat.le_succ _) (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.le_of_lt lt)) 3), R⟩
  | inr ge =>
    cases Nat.lt_or_ge d e with
    | inl lt =>
      obtain ⟨k, hk⟩ := Found.Pnp765.le_ex (d + 1) e lt
      have e2 : e = d + k + 1 := by rw [hk, Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
      rw [e2] at hc
      obtain ⟨y, R, _⟩ := eq_lt xs q o c W s1 s2 yes no h hcW hc1 hc2 hW1 hW2 h12 d k x hc hW
      exact ⟨_, y, Nat.le_refl _, R⟩
    | inr ge2 => exact absurd (Nat.le_antisymm ge2 ge) hne

theorem head_noB (xs : List (List Bool)) (q : List IIns) (o k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E : Nat)
    (h : HeadAt q o k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 Ex u a yes no E) (D : Dist c W s1 s2 s3 i t)
    (hR : Avoid R [i, t, c, W, s1, s2, s3]) (hE : Avoid Ex [c, W, s1, s2, s3, i, t, R, u, a])
    (hu : Avoid u [c, W, s1, s2, s3, i, t, R, a]) (ha : Avoid a [c, W, s1, s2, s3, i, t, R])
    (w m : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hw : w = (lg s).pc + m) (hpc : (lg s).pc < w)
    (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (hc : x c = []) (hW : x W = trs w) (ht : x t = [])
    (h1 : x s1 = []) (h2 : x s2 = []) (h3 : x s3 = []) (e : Nat) (hEx : x Ex = trs e) (hne : e = (lg s).pc -> False) :
    Exists fun N => Exists fun y => N <= 25 * (lg s).pc + 15 * m + 31 + 6 * Found.Pnp819.ones (x i) /\
      IRuns xs q N o x no y := by
  obtain ⟨N1, y1, b1, R1, _, a1, _, _, _, _, _, _, k1⟩ :=
    readR_run xs q o k c W s1 s2 s3 i t f Z O0 F T1 R eF eT X1 h.rd D hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 hR.2.2.2.2.1
      hR.2.2.2.2.2.1 hR.2.2.2.2.2.2.1 w m lg T s hk hs hw hpc x hx hc hW ht h2 h3
  have kE : y1 Ex = x Ex := k1 Ex hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
  rw [h1, Found.Pnp785.app_nil'] at a1
  obtain ⟨N2, y, b2, R2⟩ := eq_neB xs q X1 Ex s1 u a yes no h.ad.eq hE.2.2.1 hE.2.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2.2.1
    (beq_symm _ _ hu.2.2.1) (beq_symm _ _ ha.2.2.1) hu.2.2.2.2.2.2.2.2.1 e (lg s).pc hne y1 (by rw [kE]; exact hEx) a1
  exact ⟨_, y, no_arith _ _ _ _ _ _ b1 b2, iruns_seq xs q _ _ o X1 no x y1 y R1 R2⟩

end Found.Pnp1067

#print axioms Found.Pnp1067.no_arith
#print axioms Found.Pnp1067.eq_neB
#print axioms Found.Pnp1067.head_noB
