/-
  T330 piece 1011. found/Pnp1011 -- checking stages with step bounds (route (a)-2, route R1, the
  time count (viii): the diagonal step of Lemma 2.2 needs the universal check to run within
  c_p * T steps; StageSpec (Pnp970) forgets the number of steps, so StageSpecB carries a bound B
  on both the accepting and the rejecting run, and bounds add along a chain).

  StageSpecB: StageSpec with every run at most B steps. stageB_forget: a bounded stage is a stage.
  stage_seqB, stage_seqDB: chains add the bounds (the second stage may depend on the first
  condition). rglue_specB: the glue before the register stage (Pnp997) within (S + 1) + (S + 1) +
  (7 K + 2) steps when registers 25 and 17 hold at most S bits.
    * StageSpecB; stageB_forget, stage_seqB, stage_seqDB, rglue_specB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1009

namespace Found.Pnp1011

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp850 (dup_run)
open Found.Pnp861 (clr_run)
open Found.Pnp933 (UPre)
open Found.Pnp970 (StageSpec)
open Found.Pnp997 (RGlueAt upre_keep)

def StageSpecB (xs : List (List Bool)) (q : List IIns) (o o' Bad : Nat) (Pre Post : (Nat -> List Bool) -> Prop)
    (C : Prop) (B : Nat) : Prop :=
  (forall x, Pre x -> C -> Exists fun N => Exists fun y => N <= B /\ IRuns xs q N o x o' y /\ Post y) /\
    (forall x, Pre x -> (C -> False) -> Exists fun N => Exists fun y => N <= B /\ IRuns xs q N o x Bad y)

theorem stageB_forget (xs : List (List Bool)) (q : List IIns) (o o' Bad : Nat) (Pre Post : (Nat -> List Bool) -> Prop)
    (C : Prop) (B : Nat) (h : StageSpecB xs q o o' Bad Pre Post C B) : StageSpec xs q o o' Bad Pre Post C :=
  ⟨fun x hx hc => match h.1 x hx hc with | ⟨N, y, _, R, p⟩ => ⟨N, y, R, p⟩,
   fun x hx hn => match h.2 x hx hn with | ⟨N, y, _, R⟩ => ⟨N, y, R⟩⟩

theorem stage_seqDB (xs : List (List Bool)) (q : List IIns) (o o1 o2 Bad : Nat)
    (Pre Mid Post : (Nat -> List Bool) -> Prop) (C1 C2 : Prop) (B1 B2 : Nat)
    (h1 : StageSpecB xs q o o1 Bad Pre Mid C1 B1) (h2 : C1 -> StageSpecB xs q o1 o2 Bad Mid Post C2 B2)
    (d1 : C1 \/ (C1 -> False)) :
    StageSpecB xs q o o2 Bad Pre Post (C1 /\ C2) (B1 + B2) := by
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N1, y1, b1, R1, m1⟩ := h1.1 x hx hc.1
    obtain ⟨N2, y2, b2, R2, p2⟩ := (h2 hc.1).1 y1 m1 hc.2
    exact ⟨N1 + N2, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 o o1 o2 x y1 y2 R1 R2, p2⟩
  · cases d1 with
    | inr n1 =>
      obtain ⟨N1, y1, b1, R1⟩ := h1.2 x hx n1
      exact ⟨N1, y1, Nat.le_trans b1 (Nat.le_add_right _ _), R1⟩
    | inl c1 =>
      obtain ⟨N1, y1, b1, R1, m1⟩ := h1.1 x hx c1
      obtain ⟨N2, y2, b2, R2⟩ := (h2 c1).2 y1 m1 (fun c2 => hn ⟨c1, c2⟩)
      exact ⟨N1 + N2, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 o o1 Bad x y1 y2 R1 R2⟩

theorem stage_seqB (xs : List (List Bool)) (q : List IIns) (o o1 o2 Bad : Nat)
    (Pre Mid Post : (Nat -> List Bool) -> Prop) (C1 C2 : Prop) (B1 B2 : Nat)
    (h1 : StageSpecB xs q o o1 Bad Pre Mid C1 B1) (h2 : StageSpecB xs q o1 o2 Bad Mid Post C2 B2)
    (d1 : C1 \/ (C1 -> False)) :
    StageSpecB xs q o o2 Bad Pre Post (C1 /\ C2) (B1 + B2) :=
  stage_seqDB xs q o o1 o2 Bad Pre Mid Post C1 C2 B1 B2 h1 (fun _ => h2) d1

theorem rglue_specB (xs : List (List Bool)) (q : List IIns) (o Bad w T K S : Nat) (h : RGlueAt q o)
    (x0 : Nat -> List Bool) (hK : x0 40 = trs K) :
    StageSpecB xs q o (o + 9) Bad
      (fun x => (UPre w T 0 x /\ forall r, 35 < r -> x r = x0 r) /\ (x 25).length <= S /\ (x 17).length <= S)
      (fun y => UPre w T 0 y /\ y 25 = trs K) True ((S + 1) + (S + 1) + (7 * K + 2)) := by
  refine ⟨fun x hx _ => ?_, fun _ _ hn => absurd True.intro hn⟩
  obtain ⟨y1, R1, y125, k1⟩ := clr_run xs q o 25 (o + 1) h.c25 (x 25) x rfl
  obtain ⟨y2, R2, y217, k2⟩ := clr_run xs q (o + 1) 17 (o + 2) h.c17 (y1 17) y1 rfl
  have x40 : y2 40 = trs K := by
    rw [k2 40 rfl, k1 40 rfl, hx.1.2 40 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 35) (Nat.le_add_right 36 4))]
    exact hK
  obtain ⟨y3, R3, _, y325, _, k3⟩ := dup_run xs q (o + 2) 40 25 17 h.du rfl rfl rfl K y2 x40 y217
  have e9 : o + 2 + 7 = o + 9 := Nat.add_assoc o 2 7
  rw [e9] at R3
  have b17 : (y1 17).length <= S := by rw [k1 17 rfl]; exact hx.2.2
  refine ⟨_, y3, Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ hx.2.1) (Nat.succ_le_succ b17)) (Nat.le_refl _),
    iruns_seq xs q _ _ o (o + 2) (o + 9) x y2 y3 (iruns_seq xs q _ _ o (o + 1) (o + 2) x y1 y2 R1 R2) R3,
    upre_keep w T 0 x y3 hx.1.1 (fun r r25 r17 r40 => by rw [k3 r r40 r25 r17, k2 r r17, k1 r r25]), ?_⟩
  rw [y325, k2 25 rfl, y125]
  exact Found.Pnp785.app_nil' _

end Found.Pnp1011

#print axioms Found.Pnp1011.stageB_forget
#print axioms Found.Pnp1011.stage_seqDB
#print axioms Found.Pnp1011.stage_seqB
#print axioms Found.Pnp1011.rglue_specB
