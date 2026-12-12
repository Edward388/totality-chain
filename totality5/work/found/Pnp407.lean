/-
  T330 piece 407. found/Pnp407 -- one step of a multi-tape Turing machine as a program tree
  (direction TM -> RM of P_RM = P_TM).

  Registers: 18 holds the state (m bits); tape j keeps its stacks in rL j, rR j (Pnp405), cells of
  w + 2 bits. Enc M sc x says the registers x hold the stack configuration sc. The tree oneT pops
  the state; if it halts, it goes on with H q; otherwise it reads the head cells of the tapes
  0 .. nt (Pnp406), runs the actions of all tapes (Pnp405), pushes the next state and jumps to
  root. Proved:
    * one_step: from a non-halting sc it jumps to root with registers holding stepS M sc (Pnp401),
      the other registers unchanged, in at most 1 + m + 3 (w + 2)(nt + 1) + (w + 2)(nt + 1) + m steps;
    * one_halt: from a halting sc it goes on with H q, register 18 emptied, after m steps.
    * Enc, Vf, Mf, finT, chF, bodyT, leafT, oneT;
    * app_nil', cond_t, cond_f, tail_len, mvS_len, r18L, r18R, lt0, lt0', syms_L, stepS_f,
      one_halt, one_step.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp406
import found.Pnp401

namespace Found.Pnp407

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp386 (Mv MTM fixL fixL_len)
open Found.Pnp388 (dbl)
open Found.Pnp400 (tailC mvS)
open Found.Pnp401 (SC symS symsS selSC selLL stepT stepS)
open Found.Pnp402 (PT tgT rgT stT)
open Found.Pnp403 (pushL push_sem rd rd_sem)
open Found.Pnp404 (flat AllLen beq_symm)
open Found.Pnp405 (rL rR chainT chain_sem beq_addr rLR)
open Found.Pnp406 (symL readT read_sem topSym topSym_read)
open Found.Pnp118 (le_ble)

/-- The registers x hold the stack configuration sc. -/
def Enc (M : MTM) (sc : SC) (x : Nat -> List Bool) : Prop :=
  x 18 = sc.q /\ sc.q.length = M.m /\
  (forall i, i <= M.nt -> AllLen (M.w + 2) (sc.Ls i) /\ AllLen (M.w + 2) (sc.Rs i) /\
    x (rL i) = flat (sc.Ls i) /\ x (rR i) = flat (sc.Rs i))

def Vf (M : MTM) (q : List Bool) (ss : List (List Bool)) (i : Nat) : List Bool := fixL (M.w + 2) (M.write q ss i)
def Mf (M : MTM) (q : List Bool) (ss : List (List Bool)) (i : Nat) : Mv := M.move q ss i
def finT (M : MTM) (root : Nat) (q : List Bool) (ss : List (List Bool)) : PT :=
  pushL 18 (fixL M.m (M.next q ss)) (.jmpTo root)
def chF (M : MTM) (root : Nat) (q : List Bool) (ss : List (List Bool)) : PT :=
  chainT (M.w + 2) (Vf M q ss) (Mf M q ss) (finT M root q ss) (M.nt + 1) 0
def bodyT (M : MTM) (root : Nat) (q : List Bool) : PT := readT (M.w + 1) (M.nt + 1) 0 (chF M root q)
def leafT (M : MTM) (root : Nat) (H : List Bool -> PT) (q : List Bool) : PT := cond (M.halt q) (H q) (bodyT M root q)

/-- One step of M: pop the state, then halt (H) or read, act, push the next state, jump to root. -/
def oneT (M : MTM) (root : Nat) (H : List Bool -> PT) : PT := rd 18 (.jmpTo root) M.m (leafT M root H)

theorem app_nil' : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (app_nil' l)

theorem cond_t (b : Bool) (a c : PT) (h : b = true) : cond b a c = a := by
  subst h
  rfl

theorem cond_f (b : Bool) (a c : PT) (h : b = false) : cond b a c = c := by
  subst h
  rfl

theorem tail_len (n : Nat) : forall R : List (List Bool), AllLen n R -> AllLen n (tailC R)
  | [], _ => trivial
  | _ :: _, h => h.2

theorem mvS_len (n : Nat) (v : List Bool) (hv : v.length = n) : forall (mv : Mv) (L R : List (List Bool)),
    AllLen n L -> AllLen n R -> AllLen n (mvS v mv L R).1 /\ AllLen n (mvS v mv L R).2
  | .rt, _, R, hL, hR => ⟨⟨hv, hL⟩, tail_len n R hR⟩
  | .lt, [], R, _, hR => ⟨trivial, ⟨hv, tail_len n R hR⟩⟩
  | .lt, _ :: _, R, hL, hR => ⟨hL.2, ⟨hL.1, ⟨hv, tail_len n R hR⟩⟩⟩
  | .st, _, R, hL, hR => ⟨hL, ⟨hv, tail_len n R hR⟩⟩

theorem r18L (j : Nat) : Nat.beq 18 (rL j) = false :=
  (beq_addr 0 (dbl j + 2) 18).trans (rfl : Nat.beq 0 (dbl j + 2) = false)

theorem r18R (j : Nat) : Nat.beq 18 (rR j) = false :=
  (beq_addr 0 (dbl j + 3) 18).trans (rfl : Nat.beq 0 (dbl j + 3) = false)

theorem lt0 {j n : Nat} (h : j < 0 + (n + 1)) : j <= n := by
  rw [Nat.zero_add] at h
  exact Nat.le_of_lt_succ h

theorem lt0' {j n : Nat} (h : j <= n) : j < 0 + (n + 1) := by
  rw [Nat.zero_add]
  exact Nat.lt_succ_of_le h

/-- The symbols the stack machine reads are the cells readT reads. -/
theorem syms_L (M : MTM) (sc : SC) : forall n k, (forall j, k <= j -> j < k + n -> AllLen (M.w + 2) (sc.Rs j)) ->
    symsS M sc k n = symL (M.w + 2) sc.Rs k n
  | 0, _, _ => rfl
  | n + 1, k, h => by
    have h0 := h k (Nat.le_refl k) (Nat.lt_succ_of_le (Nat.le_add_right k n))
    show symS M sc k :: symsS M sc (k + 1) n = topSym (M.w + 2) (sc.Rs k) :: symL (M.w + 2) sc.Rs (k + 1) n
    rw [syms_L M sc n (k + 1) (fun j hj1 hj2 => h j (Nat.le_trans (Nat.le_succ k) hj1) (by
      rw [Nat.add_right_comm k 1 n] at hj2
      exact hj2))]
    exact congrArg (fun z => z :: symL (M.w + 2) sc.Rs (k + 1) n) (topSym_read (M.w + 2) (sc.Rs k) h0)

theorem stepS_f (M : MTM) (sc : SC) (hh : M.halt sc.q = false) :
    stepS M sc = SC.mk (fixL M.m (M.next sc.q (symsS M sc 0 (M.nt + 1))))
      (fun i => selLL (Nat.ble i M.nt) (stepT M sc (symsS M sc 0 (M.nt + 1)) i).1 (sc.Ls i))
      (fun i => selLL (Nat.ble i M.nt) (stepT M sc (symsS M sc 0 (M.nt + 1)) i).2 (sc.Rs i)) := by
  show selSC (M.halt sc.q) sc _ = _
  rw [hh]
  try rfl

/-- A halting state: go on with H q, register 18 emptied. -/
theorem one_halt (M : MTM) (root : Nat) (H : List Bool -> PT) (sc : SC) (x : Nat -> List Bool)
    (he : Enc M sc x) (hh : M.halt sc.q = true) :
    tgT (oneT M root H) x = tgT (H sc.q) (upd x 18 []) /\
    (forall r, rgT (oneT M root H) x r = rgT (H sc.q) (upd x 18 []) r) /\
    stT (oneT M root H) x = stT (H sc.q) (upd x 18 []) + M.m := by
  have ⟨hq, hm, _⟩ := he
  have ⟨d1, d2, d3⟩ := rd_sem 18 (PT.jmpTo root) M.m (leafT M root H) x sc.q [] hm (hq.trans (app_nil' sc.q).symm)
  have ec : leafT M root H sc.q = H sc.q := cond_t _ _ _ hh
  exact ⟨d1.trans (congrArg (fun t => tgT t (upd x 18 [])) ec),
    fun r => (d2 r).trans (congrArg (fun t => rgT t (upd x 18 []) r) ec),
    d3.trans (congrArg (fun t => stT t (upd x 18 []) + M.m) ec)⟩

/-- A non-halting state: one step of the stack machine, then jump to root. -/
theorem one_step (M : MTM) (root : Nat) (H : List Bool -> PT) (sc : SC) (x : Nat -> List Bool)
    (he : Enc M sc x) (hh : M.halt sc.q = false) :
    Exists fun y => Enc M (stepS M sc) y /\
      (forall r, Nat.beq r 18 = false -> (forall j, j <= M.nt -> Nat.beq r (rL j) = false /\ Nat.beq r (rR j) = false) ->
        y r = x r) /\
      tgT (oneT M root H) x = root /\ (forall r, rgT (oneT M root H) x r = y r) /\
      stT (oneT M root H) x <=
        1 + M.m + (M.w + 2 + (M.w + 2) + (M.w + 2)) * (M.nt + 1) + (M.w + 2) * (M.nt + 1) + M.m := by
  have ⟨hq, hm, hT⟩ := he
  have ⟨d1, d2, d3⟩ := rd_sem 18 (PT.jmpTo root) M.m (leafT M root H) x sc.q [] hm (hq.trans (app_nil' sc.q).symm)
  have ec : leafT M root H sc.q = bodyT M root sc.q := cond_f _ _ _ hh
  have hR : forall j, 0 <= j -> j < 0 + (M.nt + 1) ->
      AllLen (M.w + 1 + 1) (sc.Rs j) /\ upd x 18 [] (rR j) = flat (sc.Rs j) := fun j _ h =>
    ⟨(hT j (lt0 h)).2.1, (upd_other x 18 (rR j) [] (beq_symm _ _ (r18R j))).trans (hT j (lt0 h)).2.2.2⟩
  have ⟨y1, ⟨p1, p2⟩, q1, q2, q3⟩ := read_sem (M.w + 1) sc.Rs (M.nt + 1) 0 (chF M root sc.q) (upd x 18 []) hR
  have hC : forall j, 0 <= j -> j < 0 + (M.nt + 1) ->
      (Vf M sc.q (symL (M.w + 1 + 1) sc.Rs 0 (M.nt + 1)) j).length = M.w + 1 + 1 /\
      AllLen (M.w + 1 + 1) (sc.Ls j) /\ y1 (rL j) = flat (sc.Ls j) /\ y1 (rR j) = flat (tailC (sc.Rs j)) :=
    fun j h0 h => ⟨fixL_len _ _, (hT j (lt0 h)).1,
      (p2 (rL j) (fun j' _ _ => rLR j j')).trans
        ((upd_other x 18 (rL j) [] (beq_symm _ _ (r18L j))).trans (hT j (lt0 h)).2.2.1),
      p1 j h0 h⟩
  have ⟨y2, ⟨s1, s2⟩, c1, c2, c3⟩ := chain_sem (M.w + 1) (Vf M sc.q (symL (M.w + 1 + 1) sc.Rs 0 (M.nt + 1)))
    (Mf M sc.q (symL (M.w + 1 + 1) sc.Rs 0 (M.nt + 1))) sc.Ls sc.Rs
    (finT M root sc.q (symL (M.w + 1 + 1) sc.Rs 0 (M.nt + 1))) (M.nt + 1) 0 y1 hC
  have ⟨e1, e2, e3⟩ := push_sem 18 (fixL M.m (M.next sc.q (symL (M.w + 1 + 1) sc.Rs 0 (M.nt + 1)))) (PT.jmpTo root) y2
  have h18 : y2 18 = [] :=
    (s2 18 (fun j _ _ => ⟨r18L j, r18R j⟩)).trans ((p2 18 (fun j _ _ => r18R j)).trans (upd_same x 18 []))
  have hss : symsS M sc 0 (M.nt + 1) = symL (M.w + 1 + 1) sc.Rs 0 (M.nt + 1) :=
    syms_L M sc (M.nt + 1) 0 (fun j _ h => (hT j (lt0 h)).2.1)
  refine ⟨upd y2 18 (fixL M.m (M.next sc.q (symL (M.w + 1 + 1) sc.Rs 0 (M.nt + 1))) ++ y2 18), ?_, ?_,
    d1.trans ((congrArg (fun t => tgT t (upd x 18 [])) ec).trans (q1.trans (c1.trans e1))),
    fun r => (d2 r).trans ((congrArg (fun t => rgT t (upd x 18 []) r) ec).trans ((q2 r).trans ((c2 r).trans (e2 r)))),
    ?_⟩
  · rw [stepS_f M sc hh, hss]
    refine ⟨(upd_same y2 18 _).trans ((congrArg (fun z => _ ++ z) h18).trans (app_nil' _)), fixL_len _ _, ?_⟩
    intro i hi
    have hb : Nat.ble i M.nt = true := le_ble i M.nt hi
    have hmv := mvS_len (M.w + 2) (fixL (M.w + 2) (M.write sc.q (symL (M.w + 1 + 1) sc.Rs 0 (M.nt + 1)) i))
      (fixL_len _ _) (M.move sc.q (symL (M.w + 1 + 1) sc.Rs 0 (M.nt + 1)) i) (sc.Ls i) (sc.Rs i) (hT i hi).1 (hT i hi).2.1
    have ⟨t1, t2⟩ := s1 i (Nat.zero_le i) (lt0' hi)
    show AllLen (M.w + 2) (selLL (Nat.ble i M.nt) _ _) /\ AllLen (M.w + 2) (selLL (Nat.ble i M.nt) _ _) /\
      upd y2 18 _ (rL i) = flat (selLL (Nat.ble i M.nt) _ _) /\
      upd y2 18 _ (rR i) = flat (selLL (Nat.ble i M.nt) _ _)
    rw [hb]
    exact ⟨hmv.1, hmv.2, (upd_other y2 18 (rL i) _ (beq_symm _ _ (r18L i))).trans t1,
      (upd_other y2 18 (rR i) _ (beq_symm _ _ (r18R i))).trans t2⟩
  · intro r h18r hr
    exact (upd_other y2 18 r _ h18r).trans ((s2 r (fun j _ hj => hr j (lt0 hj))).trans
      ((p2 r (fun j _ hj => (hr j (lt0 hj)).2)).trans (upd_other x 18 r [] h18r)))
  · have a1 : stT (bodyT M root sc.q) (upd x 18 []) <=
        1 + M.m + (M.w + 2 + (M.w + 2) + (M.w + 2)) * (M.nt + 1) + (M.w + 2) * (M.nt + 1) :=
      Nat.le_trans q3 (Nat.add_le_add_right (Nat.le_trans c3 (Nat.add_le_add_right
        (Nat.le_of_eq (e3.trans (congrArg (fun z => 1 + z) (fixL_len _ _)))) _)) _)
    exact Nat.le_trans (Nat.le_of_eq d3) (Nat.add_le_add_right
      (Nat.le_trans (Nat.le_of_eq (congrArg (fun t => stT t (upd x 18 [])) ec)) a1) M.m)

end Found.Pnp407

#print axioms Found.Pnp407.app_nil'
#print axioms Found.Pnp407.cond_t
#print axioms Found.Pnp407.cond_f
#print axioms Found.Pnp407.tail_len
#print axioms Found.Pnp407.mvS_len
#print axioms Found.Pnp407.r18L
#print axioms Found.Pnp407.r18R
#print axioms Found.Pnp407.lt0
#print axioms Found.Pnp407.lt0'
#print axioms Found.Pnp407.syms_L
#print axioms Found.Pnp407.stepS_f
#print axioms Found.Pnp407.one_halt
#print axioms Found.Pnp407.one_step
