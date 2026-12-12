/-
  T330 piece 975. found/Pnp975 -- the range stage and the acceptance test as checking stages
  (route (a)-2, route R1: Pnp967 and Pnp960 in the form StageSpec of Pnp970, ready to be chained
  with the format stage of Pnp973).

  range_spec: from RInv 0 with T in K, the range stage reaches Done with RInv T when every record
  below T is at a place of P, and Bad otherwise (|P| <= w). acc_spec: from the start of record s
  with c and t empty, the acceptance test reaches Acc when the pc of record s is H, and Bad
  otherwise.
    * range_spec, acc_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp967
import found.Pnp960
import found.Pnp970

namespace Found.Pnp975

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp961 (InP)
open Found.Pnp967 (RInv RStageAt range_acc range_rej)
open Found.Pnp960 (AccChkAt acc_yes acc_no)
open Found.Pnp970 (StageSpec)

theorem range_spec (xs : List (List Bool)) (q : List IIns) (o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad : Nat)
    (h : RStageAt q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad)
    (hjc : Nat.beq j c = false) (htc : Nat.beq t c = false) (hjt : Nat.beq j t = false)
    (hij : Nat.beq i j = false) (hic : Nat.beq i c = false) (hit : Nat.beq i t = false)
    (hWi : Nat.beq W i = false) (hWj : Nat.beq W j = false) (hWc : Nat.beq W c = false) (hWt : Nat.beq W t = false)
    (haW : Nat.beq a W = false) (hac : Nat.beq a c = false) (haj : Nat.beq a j = false)
    (hai : Nat.beq a i = false) (hat : Nat.beq a t = false)
    (hKi : Nat.beq K i = false) (hKj : Nat.beq K j = false) (hKc : Nat.beq K c = false) (hKt : Nat.beq K t = false)
    (hKW : Nat.beq K W = false) (hKa : Nat.beq K a = false)
    (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T))
    (P : List IIns) (sP : List Bool) (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) :
    StageSpec xs q o Done Bad (fun x => RInv i t W a w 0 x /\ x K = trs T) (RInv i t W a w T)
      (forall s, s < T -> InP lg P w s) := by
  refine ⟨fun x hx hc => range_acc xs q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad h
    hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW hKa w lg T hk P sP hk2 x hx.1 hx.2 hc,
    fun x hx hn => ?_⟩
  cases Found.Pnp967.all_or_first (fun s => InP lg P w s) (Found.Pnp961.inP_dec lg P w) T with
  | inl hall => exact absurd hall hn
  | inr hf =>
    obtain ⟨t0, ht0, hn0, _⟩ := hf
    exact range_rej xs q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad h
      hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW hKa w lg T hk P sP hk2 hPw
      x hx.1 hx.2 ⟨t0, ht0, hn0⟩

theorem acc_spec (xs : List (List Bool)) (q : List IIns) (o k i c t H Acc Bad : Nat) (h : AccChkAt q o k i c t H Acc Bad)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hpc : (lg s).pc < w) :
    StageSpec xs q o Acc Bad (fun x => binV (x i) = s * (w + 2) /\ x t = [] /\ x c = []) (fun _ => True)
      ((lg s).pc = H) := by
  refine ⟨fun x hx hH => ?_, fun x hx hn => acc_no xs q o k i c t H Acc Bad h hic htc hit w lg T s hk hs hpc x
    hx.1 hx.2.1 hx.2.2 hn⟩
  obtain ⟨N, y, R⟩ := acc_yes xs q o k i c t H Acc Bad h hic htc hit w lg T s hk hs hpc x hx.1 hx.2.1 hx.2.2 hH
  exact ⟨N, y, R, True.intro⟩

end Found.Pnp975

#print axioms Found.Pnp975.range_spec
#print axioms Found.Pnp975.acc_spec
