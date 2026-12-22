/-
  T330 piece 2623. found/Pnp2623 -- H67 path (i), piece K4b-1a: a circuit evaluator on which every string is a circuit.
  A description w = 1^o 0 code is read as an output wire o and k NAND gates: each gate is two unary numbers read
  from the code (readUn), and a code that runs out gives gates (0, 0). gl k code is that gate list (|gl k c| = k,
  len_gl). The step stG takes the gate from the code and appends its NAND to the wire list (stG_val, iter_stG), and
  evG reads wire o after |w| steps: evG (enc x w) = [rdW (runN x (gl |w| code)) o] (evG_val). evG is computed on every
  string (cf_evG). So every witness string of length L is a NAND circuit with exactly L gates.
    * gl, restG, len_gl, nandB, stG, stG_val, iter_stG, ru2_le, rest_le, len_runN, it_len, x0G, evG, evG_val, lead2, cf_nandB,
      cf_stG, cf_x0G, cf_itG, cf_evG.
  CIC dependence: none.
-/
import found.Pnp2621
import found.Pnp2616
namespace Found.Pnp2623
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp238 (readUn)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf308 (lead)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp1013 (fET_le sET_le)
open Found.Pnp1049 (T)

/-- The k gates read from a code. -/
def gl : Nat -> List Bool -> List NG
  | 0, _ => []
  | k + 1, c => ((readUn c).1, (readUn (readUn c).2).1) :: gl k (readUn (readUn c).2).2

def restG : Nat -> List Bool -> List Bool
  | 0, c => c
  | k + 1, c => restG k (readUn (readUn c).2).2

theorem len_gl : forall k c, (gl k c).length = k
  | 0, _ => rfl
  | k + 1, c => by show (gl k _).length + 1 = k + 1; rw [len_gl k]

def nandB (vs c : List Bool) : List Bool := [!(rdW vs (readUn c).1 && rdW vs (readUn (readUn c).2).1)]

def stG (s : List Bool) : List Bool := enc (fET s ++ nandB (fET s) (sET s)) (readUn (readUn (sET s)).2).2

theorem stG_val (vs c : List Bool) :
    stG (enc vs c) = enc (vs ++ [!(rdW vs (readUn c).1 && rdW vs (readUn (readUn c).2).1)]) (readUn (readUn c).2).2 := by
  unfold stG nandB; rw [fET_enc, sET_enc]

theorem iter_stG : forall (k : Nat) (vs c : List Bool), iterL stG k (enc vs c) = enc (runN vs (gl k c)) (restG k c)
  | 0, _, _ => rfl
  | k + 1, vs, c => by
    show iterL stG k (stG (enc vs c)) = _
    rw [stG_val, iter_stG k]
    rfl

theorem ru2_le : forall c : List Bool, (readUn c).2.length ≤ c.length
  | [] => Nat.le_refl 0
  | false :: l => Nat.le_succ l.length
  | true :: l => Nat.le_trans (ru2_le l) (Nat.le_succ l.length)

theorem rest_le : forall k c, (restG k c).length ≤ c.length
  | 0, _ => Nat.le_refl _
  | k + 1, c => Nat.le_trans (rest_le k _) (Nat.le_trans (ru2_le _) (ru2_le c))

theorem len_runN : forall (C : List NG) (vs : List Bool), (runN vs C).length = vs.length + C.length
  | [], _ => rfl
  | g :: C, vs => by
    show (runN (vs ++ [_]) C).length = vs.length + (C.length + 1)
    rw [len_runN C, Found.Pnp2621.len_app']
    show vs.length + 1 + C.length = vs.length + (C.length + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 C.length]

theorem it_len (k : Nat) (vs c : List Bool) : (iterL stG k (enc vs c)).length ≤ (vs.length + k) + (vs.length + k) + 2 + c.length := by
  rw [iter_stG, Found.Owf140.enc_len, len_runN, len_gl]
  exact Nat.add_le_add_left (rest_le k c) _

def x0G (z : List Bool) : List Bool := enc (fET z) (readUn (sET z)).2

/-- **The evaluator: wire o after |w| gates.** -/
def evG (z : List Bool) : List Bool :=
  [rdW (fET (iterL stG (sET z).length (x0G z))) (readUn (sET z)).1]

theorem evG_val (x w : List Bool) :
    evG (enc x w) = [rdW (runN x (gl w.length (readUn w).2)) (readUn w).1] := by
  unfold evG x0G
  rw [sET_enc, fET_enc, iter_stG, fET_enc]

theorem lead2 (a b : Bool) : Found.Pnp241.selE [true] [false] (lead [a, b]) 1 = [!(a && b)] := by
  cases a <;> cases b <;> rfl

theorem cf_nandB (A C : List Bool -> List Bool) (cA : CompF T A) (cC : CompF T C) :
    CompF T (fun s => nandB (A s) (C s)) := by
  have cI : CompF T (fun s => tr (readUn (C s)).1) := Found.Pnp1013.cf_fs C _ cC (Found.Pnp240.cf_ru1 T)
  have cJ : CompF T (fun s => tr (readUn (readUn (C s)).2).1) :=
    Found.Pnp1013.cf_fs (fun s => (readUn (C s)).2) _ (Found.Pnp1013.cf_fs C _ cC (Found.Pnp240.cf_ru2 T)) (Found.Pnp240.cf_ru1 T)
  have c1 := Found.Pnp935.cf_rdW T A _ (fun s => (readUn (C s)).1) cA cI (fun _ _ => rfl)
  have c2 := Found.Pnp935.cf_rdW T A _ (fun s => (readUn (readUn (C s)).2).1) cA cJ (fun _ _ => rfl)
  have c12 : CompF T (fun s => [rdW (A s) (readUn (C s)).1] ++ [rdW (A s) (readUn (readUn (C s)).2).1]) :=
    Found.Owf274.cf_app2 T _ _ c1 c2
  refine cf_ext T _ _ (Found.Pnp1010.cf_sel T (fun _ => [true]) (fun _ => [false])
    (fun s => lead ([rdW (A s) (readUn (C s)).1] ++ [rdW (A s) (readUn (readUn (C s)).2).1])) (fun _ => 1)
    (Found.Pnp271.cf_const T [true]) (Found.Pnp271.cf_const T [false]) (Found.Pnp2445.cf_leadOf _ c12)
    (Found.Pnp271.cf_const T (tr 1))) (fun s _ => ?_)
  show nandB (A s) (C s) = Found.Pnp241.selE [true] [false] (lead [rdW (A s) (readUn (C s)).1, rdW (A s) (readUn (readUn (C s)).2).1]) 1
  rw [lead2]; rfl

theorem cf_stG : CompF T stG :=
  Found.Owf274.cf_cons2 T _ _
    (Found.Owf274.cf_app2 T _ _ cf_fET (cf_nandB fET sET cf_fET cf_sET))
    (Found.Pnp1013.cf_fs (fun s => (readUn (sET s)).2) _ (Found.Pnp1013.cf_fs sET _ cf_sET (Found.Pnp240.cf_ru2 T))
      (Found.Pnp240.cf_ru2 T))

theorem cf_x0G : CompF T x0G :=
  Found.Owf274.cf_cons2 T _ _ cf_fET (Found.Pnp1013.cf_fs sET _ cf_sET (Found.Pnp240.cf_ru2 T))

theorem cf_itG : CompF T (fun z => iterL stG (sET z).length (x0G z)) :=
  Found.Owf229.cf_iterG T T stG x0G (fun z => tr (sET z).length) (fun z => (sET z).length) cf_stG cf_x0G
    (cf_comp T T sET (fun y => tr y.length) cf_sET (Found.Owf222.cf_len _) (fun _ _ => True.intro))
    (fun _ _ => rfl) (.add (.mul (.c 5) .x) (.c 4)) (fun z _ i hi => by
      refine ⟨True.intro, ?_⟩
      show (iterL stG i (enc (fET z) (readUn (sET z)).2)).length ≤ 5 * z.length + 4
      refine Nat.le_trans (it_len i _ _) ?_
      have h1 : (fET z).length + i ≤ z.length + z.length :=
        Nat.add_le_add (fET_le z) (Nat.le_trans (Nat.le_of_lt hi) (sET_le z))
      have h2 : (readUn (sET z)).2.length ≤ z.length := Nat.le_trans (ru2_le _) (sET_le z)
      have e : 5 * z.length + 4 = (z.length + z.length) + (z.length + z.length) + 2 + (z.length + 2) := by lib_nat
      rw [e]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h1 h1) 2) (Nat.le_trans h2 (Nat.le_add_right _ 2)))

/-- **The evaluator is computed on every string.** -/
theorem cf_evG : CompF T evG :=
  Found.Pnp935.cf_rdW T _ _ (fun z => (readUn (sET z)).1) (Found.Pnp1013.cf_fs _ fET cf_itG cf_fET)
    (Found.Pnp1013.cf_fs sET _ cf_sET (Found.Pnp240.cf_ru1 T)) (fun _ _ => rfl)

end Found.Pnp2623

#print axioms Found.Pnp2623.len_gl
#print axioms Found.Pnp2623.stG_val
#print axioms Found.Pnp2623.iter_stG
#print axioms Found.Pnp2623.ru2_le
#print axioms Found.Pnp2623.rest_le
#print axioms Found.Pnp2623.len_runN
#print axioms Found.Pnp2623.it_len
#print axioms Found.Pnp2623.evG_val
#print axioms Found.Pnp2623.lead2
#print axioms Found.Pnp2623.cf_nandB
#print axioms Found.Pnp2623.cf_stG
#print axioms Found.Pnp2623.cf_x0G
#print axioms Found.Pnp2623.cf_itG
#print axioms Found.Pnp2623.cf_evG
