/-
  T330 piece 967. found/Pnp967 -- the range stage (route (a)-2, route R1: the record loop of
  Pnp904 with the range check of Pnp966 as its body; on a log string it reaches Done when the pc of
  every record is a place of the program, and Bad when some record is not; this closes the gap
  where a fetch past the end of the program code would read the tail of the input as an
  instruction).

  RInv s x: the record position at s (w + 2), t and W empty, a holding w ones. RStageAt: the loop
  at o over the counter K with the body at o + 1 and its exit D + 14 jumping back (E is the end
  read of the walk, a separate position; an earlier form used E for both, which no program meets). With |P| <= w:
  range_acc: if InP holds for every record below T, the stage reaches Done with RInv T;
  range_rej: if InP fails for some record below T, it reaches Bad.
    * RInv, RStageAt; inth_some, bits_in, bits_out, all_or_first, rinv_k, body_g, body_b, range_acc,
      range_rej.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp966
import found.Pnp961
import found.Pnp904
import found.Pnp811
import found.Pnp808

namespace Found.Pnp967

open Found.Pnp20 (upd)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns)
open Found.Pnp810 (trs)
open Found.Pnp811 (strAt_log_pc)
open Found.Pnp808 (ltB_true ltB_self)
open Found.Pnp904 (RecLoop recloop_acc recloop_rej)
open Found.Pnp961 (InP inth_split)
open Found.Pnp966 (RBodyAt rb_ok rb_bad)

def RInv (i t W a w : Nat) (s : Nat) (x : Nat -> List Bool) : Prop :=
  binV (x i) = s * (w + 2) /\ x t = [] /\ x W = [] /\ x a = trs w

structure RStageAt (q : List IIns) (o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad : Nat) : Prop where
  lp : RecLoop q o K Done (D + 14)
  bd : RBodyAt q (o + 1) k i k2 j c t W a E X A B Pp Pq Pj Pr R D (D + 14) Bad

theorem inth_some : forall (P : List IIns) (pc : Nat), pc < P.length -> Exists fun ins => inthI P pc = some ins
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: _, 0, _ => ⟨a, rfl⟩
  | _ :: P, pc + 1, h => inth_some P pc (Nat.lt_of_succ_lt_succ h)

/-- A record whose pc is a place: its bits are pc ones then a zero. -/
theorem bits_in (xs : List (List Bool)) (k w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T))
    (hs : s < T) (hpc : (lg s).pc < w) :
    (forall e, e < (lg s).pc -> strAt xs k (s * (w + 2) + e) = some true) /\
      strAt xs k (s * (w + 2) + (lg s).pc) = some false := by
  refine ⟨fun e he => ?_, ?_⟩
  · rw [strAt_log_pc xs k w lg T s e hk hs (Nat.lt_trans he hpc), ltB_true e _ he]
  · rw [strAt_log_pc xs k w lg T s _ hk hs hpc, ltB_self]

/-- A record whose pc is not a place, with |P| <= w: its first |P| bits are ones. -/
theorem bits_out (xs : List (List Bool)) (k w : Nat) (lg : Nat -> Ev) (T s : Nat) (P : List IIns)
    (hk : nthS xs k = some (encLog w lg T)) (hs : s < T) (hPw : P.length <= w) (hn : InP lg P w s -> False) :
    forall e, e < P.length -> strAt xs k (s * (w + 2) + e) = some true := fun e he => by
  have hew : e < w := Nat.lt_of_lt_of_le he hPw
  have hep : e < (lg s).pc := by
    cases Nat.lt_or_ge (lg s).pc w with
    | inr ge => exact Nat.lt_of_lt_of_le hew ge
    | inl lt =>
      cases Nat.lt_or_ge (lg s).pc P.length with
      | inl lp =>
        obtain ⟨ins, hi⟩ := inth_some P _ lp
        obtain ⟨p1, p2, hP, hl⟩ := inth_split P _ ins hi
        obtain ⟨mm, hm⟩ := Found.Pnp765.le_ex _ _ (Nat.le_of_lt lt)
        exact absurd ⟨p1, ins, p2, mm, hP, hl.symm, hm, lt⟩ hn
      | inr ge => exact Nat.lt_of_lt_of_le he ge
  rw [strAt_log_pc xs k w lg T s e hk hs hew, ltB_true e _ hep]

theorem all_or_first (D : Nat -> Prop) (dec : forall s, D s \/ (D s -> False)) : forall n : Nat,
    (forall t, t < n -> D t) \/ (Exists fun t0 => t0 < n /\ (D t0 -> False) /\ forall t, t < t0 -> D t)
  | 0 => Or.inl (fun _ h => absurd h (Nat.not_lt_zero _))
  | n + 1 => by
    cases all_or_first D dec n with
    | inr h =>
      obtain ⟨t0, a, b, c⟩ := h
      exact Or.inr ⟨t0, Nat.lt_succ_of_lt a, b, c⟩
    | inl h =>
      cases dec n with
      | inr hn => exact Or.inr ⟨n, Nat.lt_succ_self n, hn, h⟩
      | inl hd =>
        refine Or.inl (fun t ht => ?_)
        cases Nat.lt_or_ge t n with
        | inl lt => exact h t lt
        | inr ge =>
          have tn : t = n := Nat.le_antisymm (Nat.le_of_lt_succ ht) ge
          rw [tn]; exact hd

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

theorem rinv_k (i t W a w K : Nat) (hKi : Nat.beq K i = false) (hKt : Nat.beq K t = false) (hKW : Nat.beq K W = false)
    (hKa : Nat.beq K a = false) :
    forall s x x', RInv i t W a w s x -> (forall r, Nat.beq r K = false -> x' r = x r) -> RInv i t W a w s x' :=
  fun _ x x' hI hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hI
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx i (Found.Pnp831.beq_symm K i hKi)]; exact h1
    · rw [hx t (Found.Pnp831.beq_symm K t hKt)]; exact h2
    · rw [hx W (Found.Pnp831.beq_symm K W hKW)]; exact h3
    · rw [hx a (Found.Pnp831.beq_symm K a hKa)]; exact h4

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW hk hk2 in
theorem body_g (s : Nat) (x : Nat -> List Bool) (hs : s < T) (hI : RInv i t W a w s x) (hG : InP lg P w s) :
    Exists fun N => Exists fun y => IRuns xs q N (o + 1) x (D + 14) y /\ RInv i t W a w (s + 1) y /\ y K = x K := by
  obtain ⟨p1, ins, p2, mm, hP, hl, hm, hpc⟩ := hG
  obtain ⟨hx, ht, hW, ha⟩ := hI
  obtain ⟨b1, b2⟩ := bits_in xs k w lg T s hk hs hpc
  rw [hl] at b1 b2
  rw [hl] at hm
  obtain ⟨N, y, R1, yi, yt, yW, ya, yk⟩ := rb_ok xs q (o + 1) k i k2 j c t W a E X A B Pp Pq Pj Pr R D (D + 14) Bad h.bd
    hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat sP p1 ins p2 w mm (s * (w + 2)) x
    (by rw [← hP]; exact hk2) hm hx ht ha hW b1 b2
  refine ⟨N, y, R1, ⟨?_, yt, yW, ya⟩, yk K hKi hKj hKc hKt hKW⟩
  rw [yi, Nat.succ_mul]

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hk hk2 in
theorem body_b (hPw : P.length <= w) (s : Nat) (x : Nat -> List Bool) (hs : s < T) (hI : RInv i t W a w s x)
    (hn : InP lg P w s -> False) : Exists fun N => Exists fun y => IRuns xs q N (o + 1) x Bad y := by
  obtain ⟨hx, ht, hW, ha⟩ := hI
  exact rb_bad xs q (o + 1) k i k2 j c t W a E X A B Pp Pq Pj Pr R D (D + 14) Bad h.bd
    hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj sP P w (s * (w + 2)) x hk2 hx ht ha hW
    (bits_out xs k w lg T s P hk hs hPw hn)

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW hKa hk hk2 in
theorem range_acc (x : Nat -> List Bool) (hI : RInv i t W a w 0 x) (hK : x K = trs T)
    (hG : forall s, s < T -> InP lg P w s) :
    Exists fun N => Exists fun y => IRuns xs q N o x Done y /\ RInv i t W a w T y :=
  recloop_acc xs q o K Done (D + 14) T (RInv i t W a w) (fun s => InP lg P w s) (rinv_k i t W a w K hKi hKt hKW hKa)
    (fun s x hs hI hG => body_g xs q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad h
      hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW w lg T hk P sP hk2 s x hs hI hG)
    h.lp T 0 x (Nat.zero_add T) hI hK (fun s _ hs => hG s hs)

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW hKa hk hk2 in
theorem range_rej (hPw : P.length <= w) (x : Nat -> List Bool) (hI : RInv i t W a w 0 x) (hK : x K = trs T)
    (hb : Exists fun s0 => s0 < T /\ (InP lg P w s0 -> False)) :
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y := by
  obtain ⟨s0, hs0, hn0⟩ := hb
  cases all_or_first (fun s => InP lg P w s) (Found.Pnp961.inP_dec lg P w) T with
  | inl hall => exact absurd (hall s0 hs0) hn0
  | inr hf =>
    obtain ⟨t0, ht0, hn, hpre⟩ := hf
    exact recloop_rej xs q o K Done (D + 14) Bad T (RInv i t W a w) (fun s => InP lg P w s)
      (rinv_k i t W a w K hKi hKt hKW hKa)
      (fun s x hs hI hG => body_g xs q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad h
        hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat hKi hKj hKc hKt hKW w lg T hk P sP hk2 s x hs hI hG)
      (fun s x hs hI hn => body_b xs q o K Done k i k2 j c t W a E X A B Pp Pq Pj Pr R D Bad h
        hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj w lg T hk P sP hk2 hPw s x hs hI hn)
      h.lp t0 ht0 hn T 0 x (Nat.zero_add T) (Nat.zero_le t0) hI hK (fun s _ hs => hpre s hs)

end

end Found.Pnp967

#print axioms Found.Pnp967.inth_some
#print axioms Found.Pnp967.bits_in
#print axioms Found.Pnp967.bits_out
#print axioms Found.Pnp967.all_or_first
#print axioms Found.Pnp967.rinv_k
#print axioms Found.Pnp967.body_g
#print axioms Found.Pnp967.body_b
#print axioms Found.Pnp967.range_acc
#print axioms Found.Pnp967.range_rej
