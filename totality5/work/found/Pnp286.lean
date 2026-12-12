/-
  T330 piece 286. found/Pnp286 -- the decision of LX in one state bit of the track machine
  (route W, step W4c (2)).

  After PX (Pnp283) the tail pop 16 (L+1) (L+1) (L+2); jmp (L+1); jmp (L+2) (L = |PX|) is
  appended: the program PY reaches pc L + 1 + bN (LX x) and then loops there for ever (it never
  runs off its end, so the track machine never meets a missing instruction). On the track
  machine with counter width L + 3 that state is code (L+3) (L+1+bN (LX x)), whose bit L + 3 is
  LX x. So the decision is read off one fixed bit of the state, the form a Cook--Levin tableau
  pins.
    * bN, tailI, PY, tailL, frag_pre, nthI_end, len_app3, pop_pc, py_runs, thm_bit0, thm_bit1, code_bit,
      RY, WY, tyN, ly_tm, eb_tyN, lx_bit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp285

namespace Found.Pnp286

open Found.Pnp3 (PE pe)
open Found.Pnp7 (nthd)
open Found.Pnp20 (Ins Cfg nthI step run popTo exec)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp44 (TCk tmRun)
open Found.Pnp54 (stepE)
open Found.Pnp56 (mach code thm)
open Found.Pnp58 (startT tm_runs)
open Found.Pnp59 (inpR sumR progOK_sum regSz_inp shift_zero)
open Found.Owf4 (outBit)
open Found.Pnp283 (PX pxN lx_dec)
open Found.Pnp284 (EB eb_mul eb_pe eb_add eb_id eb_const eb_pxN)

def bN : Bool -> Nat
  | true => 1
  | false => 0

def tailI (L : Nat) : Ins := Ins.pop 16 (L + 1) (L + 1) (L + 2)

def tailL (L : Nat) : List Ins := [tailI L, Ins.jmp (L + 1), Ins.jmp (L + 2)]

def PY (Fs : List (List Ins)) (cf : PE) : List Ins := PX Fs cf ++ tailL (PX Fs cf).length

theorem frag_pre (P Q : List Ins) : Frag (P ++ Q) 0 P := by
  intro i ins h
  rw [Nat.zero_add, shift_zero]
  exact Found.Owf129.nthI_app_l P Q i ins h

theorem nthI_end (t : Ins) (Q : List Ins) : forall P : List Ins, nthI (P ++ t :: Q) P.length = some t
  | [] => rfl
  | _ :: P => nthI_end t Q P

theorem len_app3 (a b c : Ins) : forall P : List Ins, (P ++ [a, b, c]).length = P.length + 3
  | [] => rfl
  | _ :: P => congrArg Nat.succ (len_app3 a b c P)

theorem thm_bit0 : forall k : Nat, nthd (thm (k + 3) (k + 1)) (k + 1) = false
  | 0 => rfl
  | k + 1 => thm_bit0 k

theorem thm_bit1 : forall k : Nat, nthd (thm (k + 3) (k + 2)) (k + 1) = true
  | 0 => rfl
  | k + 1 => thm_bit1 k

theorem code_bit (L : Nat) : forall b : Bool, nthd (code (L + 3) (L + 1 + bN b)) (L + 3) = b
  | false => thm_bit0 L
  | true => thm_bit1 L

theorem pop_pc (c : Cfg) (L : Nat) : forall v : List Bool,
    (popTo c 16 (L + 1) (L + 1) (L + 2) v).pc = L + 1 + bN (outBit v)
  | [] => rfl
  | false :: _ => rfl
  | true :: _ => rfl

section
variable (Fs : List (List Ins)) (cf : PE)

theorem py_runs (hD : Found.Pnp280.DecT (PX Fs cf) (pxN Fs cf) Found.Pnp281.LX) (x : List Bool) :
    Exists fun N => Exists fun y => N <= pxN Fs cf x.length + 1 /\
      Runs (PY Fs cf) N 0 (inpR x) ((PX Fs cf).length + 1 + bN (Found.Pnp281.LX x)) y := by
  have ⟨N, y, hN, hr, hin, hout⟩ := hD x
  have fr := Found.Pnp68.frag_runs (PY Fs cf) 0 (PX Fs cf) (frag_pre _ _) N (inpR x) y hr hin
  rw [Nat.zero_add] at fr
  have h1 : Runs (PY Fs cf) 1 (PX Fs cf).length y ((PX Fs cf).length + 1 + bN (Found.Pnp281.LX x))
      (run (PY Fs cf) 1 (Cfg.mk (PX Fs cf).length y)).regs := by
    refine And.intro ?_ (fun _ => rfl)
    show (exec (Cfg.mk (PX Fs cf).length y) (nthI (PX Fs cf ++ tailI (PX Fs cf).length :: _) (PX Fs cf).length)).pc = _
    rw [nthI_end]
    show (popTo (Cfg.mk (PX Fs cf).length y) 16 ((PX Fs cf).length + 1) ((PX Fs cf).length + 1)
      ((PX Fs cf).length + 2) (y 16)).pc = _
    rw [pop_pc, hout]
  exact Exists.intro (N + 1) (Exists.intro _ (And.intro (Nat.succ_le_succ hN)
    (runs_seq (PY Fs cf) N 1 0 _ _ (inpR x) y _ fr h1)))

def RY : Nat := 14 + (sumR (PY Fs cf) + 3)
def WY : Nat := (PX Fs cf).length + 3

/-- The step bound on the track machine. -/
def tyN (n : Nat) : Nat := (pxN Fs cf n + 1) * pe stepE (n + (pxN Fs cf n + 1))

theorem ly_tm (hD : Found.Pnp280.DecT (PX Fs cf) (pxN Fs cf) Found.Pnp281.LX) (x : List Bool) :
    Exists fun K => K <= tyN Fs cf x.length /\
      (tmRun (mach (PY Fs cf) (RY Fs cf) (WY Fs cf)) K (TCk.mk (startT (RY Fs cf) (inpR x)) 0 (code (WY Fs cf) 0))).q =
        code (WY Fs cf) ((PX Fs cf).length + 1 + bN (Found.Pnp281.LX x)) /\
      nthd (tmRun (mach (PY Fs cf) (RY Fs cf) (WY Fs cf)) K (TCk.mk (startT (RY Fs cf) (inpR x)) 0 (code (WY Fs cf) 0))).q
        ((PX Fs cf).length + 3) = Found.Pnp281.LX x := by
  have ⟨N, y, hN, hr⟩ := py_runs Fs cf hD x
  have hp : (PY Fs cf).length <= WY Fs cf := by
    show (PX Fs cf ++ [tailI (PX Fs cf).length, Ins.jmp ((PX Fs cf).length + 1),
      Ins.jmp ((PX Fs cf).length + 2)]).length <= (PX Fs cf).length + 3
    rw [len_app3]
    exact Nat.le_refl _
  have ⟨K, hK, _, h2, _⟩ := tm_runs (PY Fs cf) (RY Fs cf) (WY Fs cf) hp (progOK_sum (PY Fs cf)) N 0 _ (inpR x) y hr
  have e : Found.Pnp54.regSz (inpR x) (RY Fs cf) = x.length := regSz_inp x (sumR (PY Fs cf) + 3)
  rw [e] at hK
  refine Exists.intro K (And.intro (Nat.le_trans hK (Found.Pnp285.mul_mono N _ x.length hN)) (And.intro h2 ?_))
  rw [h2]
  exact code_bit _ _

theorem eb_tyN : EB (tyN Fs cf) :=
  eb_mul _ _ (eb_add _ _ (eb_pxN Fs cf) (eb_const 1))
    (eb_pe _ (eb_add _ _ eb_id (eb_add _ _ (eb_pxN Fs cf) (eb_const 1))) stepE)

end

/-- LX is decided by one fixed state bit of one concrete track machine within an exponential bound. -/
theorem lx_bit : Exists fun Fs : List (List Ins) => Exists fun cf : PE => EB (tyN Fs cf) /\ forall x : List Bool,
    Exists fun K => K <= tyN Fs cf x.length /\
      nthd (tmRun (mach (PY Fs cf) (RY Fs cf) (WY Fs cf)) K (TCk.mk (startT (RY Fs cf) (inpR x)) 0 (code (WY Fs cf) 0))).q
        ((PX Fs cf).length + 3) = Found.Pnp281.LX x :=
  match lx_dec with
  | Exists.intro Fs (Exists.intro cf hD) => Exists.intro Fs (Exists.intro cf (And.intro (eb_tyN Fs cf) (fun x =>
      match ly_tm Fs cf hD x with
      | Exists.intro K h => Exists.intro K (And.intro h.1 h.2.2))))

end Found.Pnp286

#print axioms Found.Pnp286.frag_pre
#print axioms Found.Pnp286.nthI_end
#print axioms Found.Pnp286.len_app3
#print axioms Found.Pnp286.pop_pc
#print axioms Found.Pnp286.thm_bit0
#print axioms Found.Pnp286.thm_bit1
#print axioms Found.Pnp286.code_bit
#print axioms Found.Pnp286.py_runs
#print axioms Found.Pnp286.ly_tm
#print axioms Found.Pnp286.eb_tyN
#print axioms Found.Pnp286.lx_bit
