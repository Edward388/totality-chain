/-
  T330 piece 1048. found/Pnp1048 -- the range stage within a step bound (route (a)-2, route R1, the
  time count (viii): the record loop of Pnp967 with the bounded record body of Pnp1046; when
  T (w + 2) <= pow2 J, the program code is shorter than pow2 J and the scratch registers j and c
  hold at most S = costP P + w (11 + 18 J) + 21 + 6 J bits, every record costs at most
  3 S + 7 w + 4 steps and j, c stay within S bits, so the range stage is a StageSpecB (Pnp1011)
  with bound T (3 S + 7 w + 6) + 1).

  costP_app: costP is additive. rS: the bound S. ok_arith, bad_arith, pos_lt: the arithmetic.
  RInvB: RInv with the length bounds on j and c. range_specB: the bounded range stage.
    * costP_app, rS, ok_arith, bad_arith, pos_lt, RInvB, range_specB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1046
import found.Pnp967
import found.Pnp1012

namespace Found.Pnp1048

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp847 (costP)
open Found.Pnp9 (pow2)
open Found.Pnp961 (InP)
open Found.Pnp967 (RInv RStageAt bits_in bits_out rinv_k)
open Found.Pnp1011 (StageSpecB)

theorem costP_app : forall (p l : List IIns), costP (p ++ l) = costP p + costP l
  | [], l => (Nat.zero_add _).symm
  | i :: p, l => by
    show Found.Pnp843.costF (Found.Pnp844.flds i) + 41 + costP (p ++ l) =
      Found.Pnp843.costF (Found.Pnp844.flds i) + 41 + costP p + costP l
    rw [costP_app p l]
    exact (Nat.add_assoc _ _ _).symm

def rS (P : List IIns) (w J : Nat) : Nat := costP P + w * (11 + 18 * J) + (21 + 6 * J)

theorem ok_arith (S w a A u v : Nat) (ha : a <= A) (hS : S = A + u + (21 + v)) :
    2 * S + 7 * w + a + u + (25 + v) <= 3 * S + 7 * w + 4 := by
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left ha _) _) _)
    (Nat.le_of_eq ?_)
  rw [hS]
  lib_nat

theorem bad_arith (S w A p X v : Nat) (hp : p <= w) (hS : S = A + w * X + (21 + v)) :
    2 * S + 7 * w + 4 + (A + p * X + (12 + v)) <= 3 * S + 7 * w + 4 := by
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right X hp) A) _) _) (Nat.le.intro (k := 9) ?_)
  rw [hS]
  lib_nat

theorem pos_lt (s T w J e : Nat) (hs : s < T) (hT : T * (w + 2) <= pow2 J) (he : e <= w) :
    s * (w + 2) + e < pow2 J :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_le_of_lt he (Nat.lt_succ_of_le (Nat.le_succ w))) _)
    (by rw [← Nat.succ_mul]; exact Nat.le_trans (Nat.mul_le_mul_right _ hs) hT)

def RInvB (i t W a j c w S : Nat) (s : Nat) (x : Nat -> List Bool) : Prop :=
  RInv i t W a w s x /\ (x j).length <= S /\ (x c).length <= S

theorem range_specB (xs : List (List Bool)) (q : List IIns) (o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad : Nat)
    (h : RStageAt q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad)
    (hjc : Nat.beq j c = false) (htc : Nat.beq t c = false) (hjt : Nat.beq j t = false)
    (hij : Nat.beq i j = false) (hic : Nat.beq i c = false) (hit : Nat.beq i t = false)
    (hWi : Nat.beq W i = false) (hWj : Nat.beq W j = false) (hWc : Nat.beq W c = false) (hWt : Nat.beq W t = false)
    (haW : Nat.beq a W = false) (hac : Nat.beq a c = false) (haj : Nat.beq a j = false)
    (hai : Nat.beq a i = false) (hat : Nat.beq a t = false)
    (hKi : Nat.beq K i = false) (hKj : Nat.beq K j = false) (hKc : Nat.beq K c = false) (hKt : Nat.beq K t = false)
    (hKW : Nat.beq K W = false) (hKa : Nat.beq K a = false)
    (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T))
    (P : List IIns) (sP : List Bool) (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w)
    (J : Nat) (hT : T * (w + 2) <= pow2 J) (hC : (encP P sP).length < pow2 J) :
    StageSpecB xs q o Done Bad (fun x => RInvB i t W a j c w (rS P w J) 0 x /\ x K = trs T)
      (RInvB i t W a j c w (rS P w J) T) (forall s, s < T -> InP lg P w s)
      (T * (3 * rS P w J + 7 * w + 4 + 2) + 1) := by
  refine Found.Pnp1012.recloop_specB xs q o K Done (D + 14) Bad T (3 * rS P w J + 7 * w + 4)
    (RInvB i t W a j c w (rS P w J)) (fun s => InP lg P w s) ?_ ?_ ?_ (Found.Pnp961.inP_dec lg P w) h.lp
  · intro s x x' hI hx
    obtain ⟨h0, hj, hc⟩ := hI
    refine ⟨rinv_k i t W a w K hKi hKt hKW hKa s x x' h0 hx, ?_, ?_⟩
    · rw [hx j (beq_symm K j hKj)]; exact hj
    · rw [hx c (beq_symm K c hKc)]; exact hc
  · intro s x hs hI hG
    obtain ⟨⟨hx, ht, hW, ha⟩, hjS, hcS⟩ := hI
    obtain ⟨p1, ins, p2, mm, hP, hl, hm, hpc⟩ := hG
    obtain ⟨b1, b2⟩ := bits_in xs k w lg T s hk hs hpc
    rw [hl] at b1 b2 hm
    have hA : costP p1 <= costP P := by
      rw [hP, costP_app]; exact Nat.le_add_right _ _
    obtain ⟨N, y, bN, R1, yi, yt, yW, ya, lj, lc, yk⟩ := Found.Pnp1046.rb_okB xs q (o + 1) k i k2 j c t W a E X A B
      Pp Pq Pj Pr R D (D + 14) Bad h.bd hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat J (rS P w J) sP p1 ins
      p2 w mm (s * (w + 2)) x (by rw [← hP]; exact hk2) hm hx ht ha hW b1 b2 hjS hcS
      (pos_lt s T w J w hs hT (Nat.le_refl w)) (by rw [← hP]; exact hC)
    have hLe : costP p1 + w * (11 + 18 * J) + (21 + 6 * J) <= rS P w J :=
      Nat.add_le_add_right (Nat.add_le_add_right hA _) _
    refine ⟨N, y, Nat.le_trans bN (ok_arith _ w _ _ _ _ hA rfl), R1,
      ⟨⟨?_, yt, yW, ya⟩, Nat.le_trans lj hLe, Nat.le_trans lc hLe⟩, yk K hKi hKj hKc hKt hKW⟩
    rw [yi, Nat.succ_mul]
  · intro s x hs hI hn
    obtain ⟨⟨hx, ht, hW, ha⟩, hjS, hcS⟩ := hI
    obtain ⟨N, y, bN, R1⟩ := Found.Pnp1046.rb_badB xs q (o + 1) k i k2 j c t W a E X A B Pp Pq Pj Pr R D (D + 14) Bad h.bd
      hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj J (rS P w J) sP P w (s * (w + 2)) x hk2 hx ht ha hW
      (bits_out xs k w lg T s P hk hs hPw hn) hjS hcS (pos_lt s T w J P.length hs hT hPw) hC
    exact ⟨N, y, Nat.le_trans bN (bad_arith _ w _ _ _ _ hPw rfl), R1⟩

end Found.Pnp1048

#print axioms Found.Pnp1048.costP_app
#print axioms Found.Pnp1048.ok_arith
#print axioms Found.Pnp1048.bad_arith
#print axioms Found.Pnp1048.pos_lt
#print axioms Found.Pnp1048.range_specB
