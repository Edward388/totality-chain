/-
  T330 piece 2368. found/Pnp2368 -- the pass counter of the replay verifier (cell 3, step (S0')).

  The register loop (Pnp2365) runs R passes with R >= regB p and R >= 1 (Pnp2366). ins_le, regB_cat, regB_enc: the
  number of registers regB p (Pnp2302) is at most the code length |encP p|, so R = |encP p| + 1 serves. onesP A B
  (3 instructions) turns every bit of A into a 1 on B; ones_run counts its steps. cntP (16 instructions): COPY 20 ->
  33, 34, MVALL 33 -> 20 (puts the code back), ONES 34 -> 37 and one more 1 on 37. cnt_run: with 33, 34, 37 empty it
  leaves 37 = 1^(|x 20| + 1) and every other register as it was, within 10 |x 20| + 4 steps.
    * ins_le, regB_cat, regB_enc, onesP, ones_run, cntP, bnd_c, cnt_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2367
import found.Pnp252
import lib.Semi

namespace Found.Pnp2368

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp70 (run1_pop_cons run1_pop_nil)
open Found.Pnp78 (copyP)
open Found.Pnp238 (encI encP unC)
open Found.Pnp650 (len_app)
open Found.Pnp2302 (regB insR)
open Found.Pnp2342 (cat frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2345 (runs0 push_after jmp_after)
open Found.Pnp2347 (frag_pre runs_N mvall_after)
open Found.Pnp2349 (copy_after bsel_same)
open Found.Pnp2352 (enc_end rev_rev)
open Found.Pnp2353 (len_rev)
open Found.Pnp2360 (app_nil2)

theorem ins_le (i : Ins) : insR i <= (encI i).length := by
  cases i with
  | push r b =>
    show r + 1 <= (unC r ++ [b]).length + 1 + 1
    rw [len_app]
    exact Nat.le_trans (Found.Pnp252.unC_len r) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ 1)))
  | pop r e z w =>
    show r + 1 <= (unC r ++ (unC e ++ (unC z ++ unC w))).length + 1 + 1
    rw [len_app]
    exact Nat.le_trans (Found.Pnp252.unC_len r) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ 1)))
  | jmp l => exact Nat.zero_le _

theorem regB_cat : forall p : List Ins, regB p <= (cat p).length
  | [] => Nat.le_refl 0
  | i :: p => by
    show insR i + regB p <= (encI i ++ cat p).length
    rw [len_app]
    exact Nat.add_le_add (ins_le i) (regB_cat p)

theorem regB_enc (p : List Ins) : regB p <= (encP p).length := by
  rw [enc_end, len_app]
  exact Nat.le_trans (regB_cat p) (Nat.le_add_right _ _)

def onesP (A B : Nat) : List Ins := [.pop A 3 1 1, .push B true, .jmp 0]

theorem ones_run (prog : List Ins) (o A B : Nat) (hf : Frag prog o (onesP A B)) (hAB : Nat.beq A B = false) :
    forall (l : List Bool) (n : Nat) (x : Nat -> List Bool), x A = l -> x B = tr n ->
    Exists fun y => Runs prog (3 * l.length + 1) o x (o + 3) y /\ y A = [] /\ y B = tr (l.length + n) /\
      (forall i, Nat.beq i A = false -> Nat.beq i B = false -> y i = x i)
  | [], n, x, hA, hB => Exists.intro x (And.intro (run1_pop_nil prog o A (o + 3) (o + 1) (o + 1) (hf 0 _ rfl) x hA)
      (And.intro hA (And.intro (by rw [hB]; exact congrArg tr (Nat.zero_add n).symm) (fun _ _ _ => rfl))))
  | b :: l, n, x, hA, hB => by
    have s0 := run1_pop_cons prog o A (o + 3) (o + 1) (o + 1) (hf 0 _ rfl) x b l hA
    rw [bsel_same] at s0
    have s1 := push_after prog 1 o x _ _ s0 B true (hf 1 _ rfl)
    have s2 := jmp_after prog _ o x _ _ s1 (o + 0) (hf 2 _ rfl)
    have qA : upd (upd x A l) B (true :: upd x A l B) A = l := by rw [upd_other _ B A _ hAB, upd_same]
    have qB : upd (upd x A l) B (true :: upd x A l B) B = tr (n + 1) := by
      rw [upd_same, upd_other _ A B _ (Found.Pnp70.nsym A B hAB), hB]
      rfl
    cases ones_run prog o A B hf hAB l (n + 1) _ qA qB with
    | intro y hy =>
    have s3 := runs_seq _ _ _ _ _ _ _ _ _ s2 hy.1
    refine Exists.intro y (And.intro (runs_N _ _ _ _ _ _ _ s3 ?_) (And.intro hy.2.1 (And.intro ?_ ?_)))
    · show 1 + 1 + 1 + (3 * l.length + 1) = 3 * (l.length + 1) + 1
      lib_nat
    · rw [hy.2.2.1]
      have e : l.length + (n + 1) = l.length + 1 + n := by lib_nat
      rw [e]
      rfl
    · intro i a b'
      rw [hy.2.2.2 i a b', upd_other _ B i _ b', upd_other _ A i _ a]

def cntP : List Ins := copyP 20 33 34 ++ ((mvallP 33 20).map (shift 7) ++ ((onesP 34 37).map (shift 12) ++ [.push 37 true]))


theorem bnd_c (L : Nat) : 0 + (4 * L + 1) + (3 * (L + 0) + 1) + (3 * (L + 0) + 1) + 1 = 10 * L + 4 := by lib_nat

set_option maxRecDepth 4000 in
theorem cnt_run (prog : List Ins) (o : Nat) (hf : Frag prog o cntP) (x : Nat -> List Bool) (h33 : x 33 = [])
    (h34 : x 34 = []) (h37 : x 37 = []) :
    Exists fun y => Runs prog (10 * (x 20).length + 4) o x (o + 16) y /\ y 37 = tr ((x 20).length + 1) /\
      (forall i, Nat.beq i 37 = false -> y i = x i) := by
  have hfc : Frag prog o (copyP 20 33 34) := frag_pre prog o _ _ hf
  have hfm : Frag prog (o + 7) (mvallP 33 20) := frag_mid prog o (copyP 20 33 34) (mvallP 33 20) _ hf
  have hfo : Frag prog (o + 12) (onesP 34 37) :=
    frag_mid prog o (copyP 20 33 34 ++ (mvallP 33 20).map (shift 7)) (onesP 34 37) [.push 37 true] hf
  have s1 := copy_after prog 0 o x o x (runs0 prog o x) 20 33 34 hfc rfl rfl rfl
  have a20 : upd (upd (upd x 20 []) 33 (revApp (x 20) (x 33))) 34 (revApp (x 20) (x 34)) 20 = [] := by
    rw [upd_other _ 34 20 _ rfl, upd_other _ 33 20 _ rfl, upd_same]
  have a33 : upd (upd (upd x 20 []) 33 (revApp (x 20) (x 33))) 34 (revApp (x 20) (x 34)) 33 = revApp (x 20) [] := by
    rw [upd_other _ 34 33 _ rfl, upd_same, h33]
  have a34 : upd (upd (upd x 20 []) 33 (revApp (x 20) (x 33))) 34 (revApp (x 20) (x 34)) 34 = revApp (x 20) [] := by
    rw [upd_same, h34]
  have aK : forall i, Nat.beq i 20 = false -> Nat.beq i 33 = false -> Nat.beq i 34 = false ->
      upd (upd (upd x 20 []) 33 (revApp (x 20) (x 33))) 34 (revApp (x 20) (x 34)) i = x i := by
    intro i b0 b3 b4
    rw [upd_other _ 34 i _ b4, upd_other _ 33 i _ b3, upd_other _ 20 i _ b0]
  generalize upd (upd (upd x 20 []) 33 (revApp (x 20) (x 33))) 34 (revApp (x 20) (x 34)) = y1 at s1 a20 a33 a34 aK
  have s2 := mvall_after prog _ o x _ _ s1 33 20 hfm rfl
  rw [a33, a20] at s2
  have b20 : upd (upd y1 33 []) 20 (revApp (revApp (x 20) []) []) 20 = x 20 := by
    rw [upd_same, rev_rev, app_nil2]
    rfl
  have b34 : upd (upd y1 33 []) 20 (revApp (revApp (x 20) []) []) 34 = revApp (x 20) [] := by
    rw [upd_other _ 20 34 _ rfl, upd_other _ 33 34 _ rfl, a34]
  have b37 : upd (upd y1 33 []) 20 (revApp (revApp (x 20) []) []) 37 = tr 0 := by
    rw [upd_other _ 20 37 _ rfl, upd_other _ 33 37 _ rfl, aK 37 rfl rfl rfl, h37]
    rfl
  have bK : forall i, Nat.beq i 34 = false -> Nat.beq i 37 = false ->
      upd (upd y1 33 []) 20 (revApp (revApp (x 20) []) []) i = x i := by
    intro i b4 _
    cases c0 : Nat.beq i 20 with
    | true => rw [Nat.eq_of_beq_eq_true c0]; exact b20
    | false =>
      cases c3 : Nat.beq i 33 with
      | true => rw [Nat.eq_of_beq_eq_true c3, upd_other _ 20 33 _ rfl, upd_same, h33]
      | false => rw [upd_other _ 20 i _ c0, upd_other _ 33 i _ c3, aK i c0 c3 b4]
  generalize upd (upd y1 33 []) 20 (revApp (revApp (x 20) []) []) = y2 at s2 b20 b34 b37 bK
  cases ones_run prog (o + 12) 34 37 hfo rfl (revApp (x 20) []) 0 y2 b34 b37 with
  | intro y3 hy3 =>
  have s3 := runs_seq _ _ _ _ _ _ _ _ _ s2 hy3.1
  have s4 := push_after prog _ o x _ _ s3 37 true (hf 15 _ rfl)
  rw [hy3.2.2.1, len_rev] at s4
  refine Exists.intro _ (And.intro (runs_N _ _ _ _ _ _ _ s4 ?_) (And.intro ?_ ?_))
  · exact bnd_c _
  · rw [upd_same]
    rfl
  · intro i h7
    cases c4 : Nat.beq i 34 with
    | true =>
      rw [Nat.eq_of_beq_eq_true c4, upd_other _ 37 34 _ rfl, hy3.2.1, h34]
    | false =>
      rw [upd_other _ 37 i _ h7, hy3.2.2.2 i c4 h7, bK i c4 h7]

end Found.Pnp2368
#print axioms Found.Pnp2368.ins_le
#print axioms Found.Pnp2368.regB_cat
#print axioms Found.Pnp2368.regB_enc
#print axioms Found.Pnp2368.onesP
#print axioms Found.Pnp2368.ones_run
#print axioms Found.Pnp2368.cntP
#print axioms Found.Pnp2368.bnd_c
#print axioms Found.Pnp2368.cnt_run
