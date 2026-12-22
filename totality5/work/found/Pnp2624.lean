/-
  T330 piece 2624. found/Pnp2624 -- H67 path (i), piece K4b-1b: the evaluator of Pnp2623 runs every encoded circuit.
  encG writes each NAND gate as two unary numbers. Reading |C| + k gates from encG C ++ r gives C followed by k gates
  read from r (gl_enc); extra gates do not change earlier wires (runN_app, runN_pre, rdW_app). So for any padding r,
  evG (enc x (1^o 0 ++ encG C ++ r)) = [rdW (runN x C) o] when o < |x| + |C| (ev_circ), and for every length
  L >= |1^o 0 ++ encG C| some witness of length exactly L does this (ev_exact).
    * encG, len_encG, gl_enc, runN_app, app_nil2, runN_pre, rdW_app, ev_circ, ev_exact.
  CIC dependence: none.
-/
import found.Pnp2623
namespace Found.Pnp2624
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp238 (readUn unC read_un)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN)
open Found.Pnp2623 (gl evG evG_val len_runN)
open Found.Owf140 (app_assoc')

def encG : List NG -> List Bool
  | [] => []
  | g :: C => unC g.1 ++ (unC g.2 ++ encG C)

theorem len_encG : forall C : List NG, C.length ≤ (encG C).length
  | [] => Nat.le_refl 0
  | g :: C => by
    show C.length + 1 ≤ (unC g.1 ++ (unC g.2 ++ encG C)).length
    rw [Found.Pnp2621.len_app', Found.Pnp2621.len_app']
    have h1 : 1 ≤ (unC g.1).length := by
      show 1 ≤ (tr g.1 ++ [false]).length
      rw [Found.Pnp2621.len_app']; exact Nat.le_add_left 1 _
    rw [Nat.add_comm C.length 1]
    exact Nat.add_le_add h1 (Nat.le_trans (len_encG C) (Nat.le_add_left _ _))

theorem gl_enc : forall (C : List NG) (k : Nat) (r : List Bool), gl (C.length + k) (encG C ++ r) = C ++ gl k r
  | [], k, r => by show gl (0 + k) r = gl k r; rw [Nat.zero_add]
  | g :: C, k, r => by
    have e : (g :: C).length + k = (C.length + k) + 1 := Nat.add_right_comm C.length 1 k
    rw [e]
    show gl ((C.length + k) + 1) ((unC g.1 ++ (unC g.2 ++ encG C)) ++ r) = g :: (C ++ gl k r)
    rw [app_assoc', app_assoc']
    show ((readUn (unC g.1 ++ (unC g.2 ++ (encG C ++ r)))).1,
        (readUn (readUn (unC g.1 ++ (unC g.2 ++ (encG C ++ r)))).2).1) ::
      gl (C.length + k) (readUn (readUn (unC g.1 ++ (unC g.2 ++ (encG C ++ r)))).2).2 = g :: (C ++ gl k r)
    rw [read_un, read_un, gl_enc C k r]

theorem runN_app : forall (C D : List NG) (vs : List Bool), runN vs (C ++ D) = runN (runN vs C) D
  | [], _, _ => rfl
  | _ :: C, D, _ => runN_app C D _

theorem app_nil2 : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => congrArg (b :: ·) (app_nil2 l)

theorem runN_pre : forall (D : List NG) (vs : List Bool), Exists fun e => runN vs D = vs ++ e
  | [], vs => ⟨[], (app_nil2 vs).symm⟩
  | g :: D, vs => by
    obtain ⟨e, he⟩ := runN_pre D (vs ++ [!(rdW vs g.1 && rdW vs g.2)])
    refine ⟨[!(rdW vs g.1 && rdW vs g.2)] ++ e, ?_⟩
    show runN (vs ++ [_]) D = _
    rw [he, app_assoc']

theorem rdW_app : forall (l m : List Bool) (o : Nat), o < l.length -> rdW (l ++ m) o = rdW l o
  | [], _, o, h => absurd h (Nat.not_lt_zero o)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, m, o + 1, h => rdW_app l m o (Nat.lt_of_succ_lt_succ h)

/-- **An encoded circuit with any padding is run by the evaluator.** -/
theorem ev_circ (x : List Bool) (C : List NG) (o : Nat) (r : List Bool) (ho : o < x.length + C.length) :
    evG (enc x (unC o ++ (encG C ++ r))) = [rdW (runN x C) o] := by
  rw [evG_val, read_un]
  have hl : C.length ≤ (unC o ++ (encG C ++ r)).length := by
    rw [Found.Pnp2621.len_app', Found.Pnp2621.len_app']
    exact Nat.le_trans (len_encG C) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  obtain ⟨k, hk⟩ := Found.Pnp765.le_ex _ _ hl
  rw [hk, gl_enc, runN_app]
  obtain ⟨e, he⟩ := runN_pre (gl k r) (runN x C)
  rw [he, rdW_app _ _ _ (by rw [len_runN]; exact ho)]

/-- **For every length L at least the encoding length, some witness of length L runs C.** -/
theorem ev_exact (C : List NG) (o L : Nat) (hL : (unC o ++ encG C).length ≤ L) :
    Exists fun w : List Bool => w.length = L /\
      forall x : List Bool, o < x.length + C.length -> evG (enc x w) = [rdW (runN x C) o] := by
  obtain ⟨p, hp⟩ := Found.Pnp765.le_ex _ _ hL
  refine ⟨unC o ++ (encG C ++ tr p), ?_, fun x ho => ev_circ x C o (tr p) ho⟩
  rw [<- app_assoc', Found.Pnp2621.len_app', Found.Owf147.tr_len, hp]

end Found.Pnp2624

#print axioms Found.Pnp2624.len_encG
#print axioms Found.Pnp2624.gl_enc
#print axioms Found.Pnp2624.runN_app
#print axioms Found.Pnp2624.app_nil2
#print axioms Found.Pnp2624.runN_pre
#print axioms Found.Pnp2624.rdW_app
#print axioms Found.Pnp2624.ev_circ
#print axioms Found.Pnp2624.ev_exact
