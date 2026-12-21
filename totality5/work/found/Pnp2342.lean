/-
  T330 piece 2342. found/Pnp2342 -- skipping the first n instructions of a program code (cell 3, step (S0'): the
  fetch of the replay verifier walks past the instructions before the counter).

  frag_mid: a fragment S placed inside a program as pre ++ map (shift |pre|) S ++ post is a fragment at offset
  o + |pre| (shift_shift, nthI_map, nthI_app_left, nthI_app_right); every larger fragment of the verifier is
  assembled this way. cat p is the concatenation of the instruction codes of p. SKIPN K C D: pop K (empty -> end),
  SKIPI (Pnp2341) at offset 1, jump back (end 40). skipn_run: with K = 1^|p1| and C = cat p1 ++ c the run reaches
  o + 40 in skN p1 steps with C = c, D = revApp (cat p1) d, K empty and every other register kept;
  skN_le: skN p1 <= 3 |cat p1| + 2 |p1| + 1.
    * shift_shift, nthI_map, nthI_app_left, nthI_app_right, frag_mid, cat, loopP, skN, skipn_run, skN_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2341
import lib.Semi

namespace Found.Pnp2342

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same upd_other revApp nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp70 (run1_jmp run1_pop_cons run1_pop_nil nsym)
open Found.Pnp238 (encI)
open Found.Pnp23 (tr tr_len revApp_app)
open Found.Pnp650 (len_app)
open Found.Owf140 (app_assoc')
open Found.Pnp2341 (skipP skC skC_le skip_run)

theorem shift_shift (o k : Nat) (ins : Ins) : shift o (shift k ins) = shift (o + k) ins := by
  cases ins with
  | push r b => rfl
  | pop r e z w =>
    show Ins.pop r (o + (k + e)) (o + (k + z)) (o + (k + w)) = Ins.pop r (o + k + e) (o + k + z) (o + k + w)
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  | jmp l =>
    show Ins.jmp (o + (k + l)) = Ins.jmp (o + k + l)
    rw [Nat.add_assoc]

theorem nthI_map (f : Ins -> Ins) : forall (S : List Ins) (i : Nat) (ins : Ins), nthI S i = some ins ->
    nthI (S.map f) i = some (f ins)
  | [], _, _, h => by cases h
  | a :: _, 0, ins, h => by cases h; rfl
  | _ :: S, i + 1, ins, h => nthI_map f S i ins h

theorem nthI_app_left (B : List Ins) : forall (A : List Ins) (i : Nat) (ins : Ins), nthI A i = some ins ->
    nthI (A ++ B) i = some ins
  | [], _, _, h => by cases h
  | a :: _, 0, ins, h => h
  | _ :: A, i + 1, ins, h => nthI_app_left B A i ins h

theorem nthI_app_right (B : List Ins) (i : Nat) : forall A : List Ins, nthI (A ++ B) (A.length + i) = nthI B i
  | [] => by
    show nthI B (0 + i) = nthI B i
    rw [Nat.zero_add]
  | a :: A => by
    have e : A.length + 1 + i = (A.length + i) + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 i, <- Nat.add_assoc]
    show nthI (a :: (A ++ B)) (A.length + 1 + i) = nthI B i
    rw [e]
    exact nthI_app_right B i A

theorem frag_mid (prog : List Ins) (o : Nat) (pre S post : List Ins)
    (hf : Frag prog o (pre ++ (S.map (shift pre.length) ++ post))) : Frag prog (o + pre.length) S := by
  intro i ins h
  have h1 := nthI_app_left post _ i _ (nthI_map (shift pre.length) S i ins h)
  have h2 : nthI (pre ++ (S.map (shift pre.length) ++ post)) (pre.length + i) = some (shift pre.length ins) := by
    rw [nthI_app_right]
    exact h1
  have h3 := hf _ _ h2
  rw [shift_shift, <- Nat.add_assoc] at h3
  exact h3

def cat : List Ins -> List Bool
  | [] => []
  | i :: p => encI i ++ cat p

def loopP (K C D : Nat) : List Ins := [.pop K 40 40 1] ++ ((skipP C D).map (shift 1) ++ [.jmp 0])

def skN : List Ins -> Nat
  | [] => 1
  | i :: p => 1 + skC i + 1 + skN p

theorem skipn_run (prog : List Ins) (o K C D : Nat) (hf : Frag prog o (loopP K C D)) (hCD : Nat.beq C D = false)
    (hKC : Nat.beq K C = false) (hKD : Nat.beq K D = false) :
    forall (p1 : List Ins) (c d : List Bool) (x : Nat -> List Bool), x K = tr p1.length -> x C = cat p1 ++ c ->
      x D = d -> Exists fun y => Runs prog (skN p1) o x (o + 40) y /\ y C = c /\ y D = revApp (cat p1) d /\
        y K = [] /\ (forall i, Nat.beq i C = false -> Nat.beq i D = false -> Nat.beq i K = false -> y i = x i)
  | [], c, d, x, hk, hc, hd =>
    Exists.intro x (And.intro (run1_pop_nil prog o K (o + 40) (o + 40) (o + 1) (hf 0 _ rfl) x hk)
      (And.intro hc (And.intro hd (And.intro hk (fun _ _ _ _ => rfl)))))
  | ins :: p, c, d, x, hk, hc, hd => by
    have s0 := run1_pop_cons prog o K (o + 40) (o + 40) (o + 1) (hf 0 _ rfl) x true (tr p.length) hk
    have hfS : Frag prog (o + 1) (skipP C D) := frag_mid prog o [.pop K 40 40 1] (skipP C D) [.jmp 0] hf
    have hc1 : upd x K (tr p.length) C = encI ins ++ (cat p ++ c) := by
      rw [upd_other x K C _ (nsym K C hKC), hc]
      exact app_assoc' (encI ins) (cat p) c
    have hd1 : upd x K (tr p.length) D = d := by rw [upd_other x K D _ (nsym K D hKD), hd]
    cases skip_run prog (o + 1) C D hfS hCD ins (cat p ++ c) d _ hc1 hd1 with
    | intro y1 hy1 =>
      have s1 := runs_seq prog 1 (skC ins) o (o + 1) (o + 1 + 38) x _ y1 s0 hy1.1
      have s2 := runs_seq prog (1 + skC ins) 1 o (o + 1 + 38) o x y1 y1 s1 (run1_jmp prog (o + 1 + 38) o (hf 39 _ rfl) y1)
      have yk : y1 K = tr p.length := (hy1.2.2.2 K hKC hKD).trans (upd_same x K _)
      cases skipn_run prog o K C D hf hCD hKC hKD p c (revApp (encI ins) d) y1 yk hy1.2.1 hy1.2.2.1 with
      | intro y hy =>
        refine Exists.intro y (And.intro (runs_seq prog (1 + skC ins + 1) (skN p) o o (o + 40) x y1 y s2 hy.1)
          (And.intro hy.2.1 (And.intro ?_ (And.intro hy.2.2.2.1 ?_))))
        · rw [hy.2.2.1]
          exact (revApp_app (encI ins) (cat p) d).symm
        · intro i h1 h2 h3
          rw [hy.2.2.2.2 i h1 h2 h3, hy1.2.2.2 i h1 h2, upd_other x K i _ h3]

theorem skN_le : forall p : List Ins, skN p <= 3 * (cat p).length + 2 * p.length + 1
  | [] => Nat.le_refl 1
  | ins :: p => by
    show 1 + skC ins + 1 + skN p <= 3 * (encI ins ++ cat p).length + 2 * (p.length + 1) + 1
    rw [len_app]
    have e : 3 * ((encI ins).length + (cat p).length) + 2 * (p.length + 1) + 1 =
        (1 + 3 * (encI ins).length + 1) + (3 * (cat p).length + 2 * p.length + 1) := by lib_nat
    rw [e]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (skC_le ins) 1) 1) (skN_le p)

end Found.Pnp2342
#print axioms Found.Pnp2342.shift_shift
#print axioms Found.Pnp2342.nthI_map
#print axioms Found.Pnp2342.nthI_app_left
#print axioms Found.Pnp2342.nthI_app_right
#print axioms Found.Pnp2342.frag_mid
#print axioms Found.Pnp2342.cat
#print axioms Found.Pnp2342.loopP
#print axioms Found.Pnp2342.skN
#print axioms Found.Pnp2342.skipn_run
#print axioms Found.Pnp2342.skN_le
