/-
  T330 piece 984. found/Pnp984 -- the range stage with a frame (route (a)-2, route R1: to chain the
  range stage with the pc stage the registers it does not use must be known to keep their values;
  the body of Pnp966 already keeps every register outside i, j, c, t, W, so the loop of Pnp904 run
  with the invariant RInv plus this frame gives the range stage with a frame).

  RFr i j c t W K x0 x: x agrees with x0 outside i, j, c, t, W, K. body_gF: one good record keeps
  the frame. range_specF: the range stage as a StageSpec from RInv 0, T in K and the frame, to
  RInv T and the frame.
    * RFr; rfr_k, body_gF, range_accF, range_specF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp975

namespace Found.Pnp984

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp799 (IRuns)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp904 (recloop_acc)
open Found.Pnp961 (InP)
open Found.Pnp966 (rb_ok)
open Found.Pnp967 (RInv RStageAt bits_in rinv_k range_rej)
open Found.Pnp970 (StageSpec)

def RFr (i j c t W K : Nat) (x0 x : Nat -> List Bool) : Prop :=
  forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false -> Nat.beq r t = false ->
    Nat.beq r W = false -> Nat.beq r K = false -> x r = x0 r

theorem rfr_k (i j c t W K : Nat) (x0 x x' : Nat -> List Bool) (hF : RFr i j c t W K x0 x)
    (hx : forall r, Nat.beq r K = false -> x' r = x r) : RFr i j c t W K x0 x' :=
  fun r ri rj rc rt rW rK => (hx r rK).trans (hF r ri rj rc rt rW rK)

section
variable (xs : List (List Bool)) (q : List IIns) (o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad : Nat)
  (h : RStageAt q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad)
  (hjc : Nat.beq j c = false) (htc : Nat.beq t c = false) (hjt : Nat.beq j t = false)
  (hij : Nat.beq i j = false) (hic : Nat.beq i c = false) (hit : Nat.beq i t = false)
  (hWi : Nat.beq W i = false) (hWj : Nat.beq W j = false) (hWc : Nat.beq W c = false) (hWt : Nat.beq W t = false)
  (haW : Nat.beq a W = false) (hac : Nat.beq a c = false) (haj : Nat.beq a j = false)
  (hai : Nat.beq a i = false) (hat : Nat.beq a t = false)
  (hKi : Nat.beq K i = false) (hKj : Nat.beq K j = false) (hKc : Nat.beq K c = false) (hKt : Nat.beq K t = false)
  (hKW : Nat.beq K W = false) (hKa : Nat.beq K a = false)
  (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T))
  (P : List IIns) (sP : List Bool) (hk2 : nthS xs k2 = some (encP P sP))

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW hk hk2 in
theorem body_gF (x0 : Nat -> List Bool) (s : Nat) (x : Nat -> List Bool) (hs : s < T)
    (hI : RInv i t W a w s x /\ RFr i j c t W K x0 x) (hG : InP lg P w s) :
    Exists fun N => Exists fun y => IRuns xs q N (o + 1) x (D + 14) y /\ (RInv i t W a w (s + 1) y /\ RFr i j c t W K x0 y) /\
      y K = x K := by
  obtain ⟨p1, ins, p2, mm, hP, hl, hm, hpc⟩ := hG
  obtain ⟨⟨hx, ht, hW, ha⟩, hF⟩ := hI
  obtain ⟨b1, b2⟩ := bits_in xs k w lg T s hk hs hpc
  rw [hl] at b1 b2
  rw [hl] at hm
  obtain ⟨N, y, R1, yi, yt, yW, ya, yk⟩ := rb_ok xs q (o + 1) k i k2 j c t W a E X A B Pp Pq Pj Pr R D (D + 14) Bad h.bd
    hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat sP p1 ins p2 w mm (s * (w + 2)) x
    (by rw [← hP]; exact hk2) hm hx ht ha hW b1 b2
  refine ⟨N, y, R1, ⟨⟨?_, yt, yW, ya⟩, fun r ri rj rc rt rW rK => (yk r ri rj rc rt rW).trans (hF r ri rj rc rt rW rK)⟩,
    yk K hKi hKj hKc hKt hKW⟩
  rw [yi, Nat.succ_mul]

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW hKa hk hk2 in
theorem range_accF (x0 x : Nat -> List Bool) (hI : RInv i t W a w 0 x) (hF : RFr i j c t W K x0 x) (hK : x K = trs T)
    (hG : forall s, s < T -> InP lg P w s) :
    Exists fun N => Exists fun y => IRuns xs q N o x Done y /\ RInv i t W a w T y /\ RFr i j c t W K x0 y :=
  recloop_acc xs q o K Done (D + 14) T (fun s y => RInv i t W a w s y /\ RFr i j c t W K x0 y) (fun s => InP lg P w s)
    (fun s y y' hy hk' => ⟨rinv_k i t W a w K hKi hKt hKW hKa s y y' hy.1 hk', rfr_k i j c t W K x0 y y' hy.2 hk'⟩)
    (fun s y hs hI hG => body_gF xs q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad h
      hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW w lg T hk P sP hk2 x0 s y hs hI hG)
    h.lp T 0 x (Nat.zero_add T) ⟨hI, hF⟩ hK (fun s _ hs => hG s hs)

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW hKa hk hk2 in
theorem range_specF (hPw : P.length <= w) (x0 : Nat -> List Bool) :
    StageSpec xs q o Done Bad (fun x => RInv i t W a w 0 x /\ x K = trs T /\ RFr i j c t W K x0 x)
      (fun y => RInv i t W a w T y /\ RFr i j c t W K x0 y) (forall s, s < T -> InP lg P w s) := by
  refine ⟨fun x hx hc => range_accF xs q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad h
    hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW hKa w lg T hk P sP hk2
    x0 x hx.1 hx.2.2 hx.2.1 hc, fun x hx hn => ?_⟩
  cases Found.Pnp967.all_or_first (fun s => InP lg P w s) (Found.Pnp961.inP_dec lg P w) T with
  | inl hall => exact absurd hall hn
  | inr hf =>
    obtain ⟨t0, ht0, hn0, _⟩ := hf
    exact range_rej xs q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad h
      hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW hKa w lg T hk P sP hk2 hPw
      x hx.1 hx.2.1 ⟨t0, ht0, hn0⟩

end

end Found.Pnp984

#print axioms Found.Pnp984.rfr_k
#print axioms Found.Pnp984.body_gF
#print axioms Found.Pnp984.range_accF
#print axioms Found.Pnp984.range_specF
