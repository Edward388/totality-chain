/-
  T330 piece 2414. found/Pnp2414 -- the program of the end-case scan (cell 3, step (S0')).

  ltP xB (3 instructions) pops 96 and 62 in step; lt_run: with 96 = l and 62 = 1^t it reaches o + 3 with 96 and 62
  empty when |l| <= t (within 2|l| + t + 2 steps) and o + xB otherwise (within 2t + 2 steps). scA k (299
  instructions) is the concrete part of the scan: scHead (Pnp2412), a jump to the power clock, MVALL 62 -> 92 (the
  clock B), and the loop at 125: DUP 92 -> 62, DUP 90 -> 96, ltP (|W| <= B), DUP 90 -> 96, MVALL 96 -> 113,
  DUP 91 -> 113 (113 = enc z0 W), a jump to the call of U, pop 116 (accepted: push 16 1 and stop), clrAll 100 80,
  incP, a jump back to 125; the exits push 16 1 or 16 0 and jump to the end. scP k appends the power clock powP
  (k+1) with a jump back to 120 and the relocated call relocP 100 (uP k) with a jump back to 202. sc_len, at_pow,
  at_ret1, at_call, at_ret2 locate these parts.
    * ltP, lt_run, app_assocI, P2, ENDs, scA, scP, scA_len, sc_len, f_pow, f_call, at_ret1, at_ret2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2413
import lib.Semi

namespace Found.Pnp2414

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len)
open Found.Pnp67 (relocP)
open Found.Pnp77 (clr clrAll)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2360 (dupP)
open Found.Pnp2391 (powP)
open Found.Pnp2398 (len_appG len_mapG pow_len frag_mid2)
open Found.Pnp2400 (uP)
open Found.Pnp2410 (incP)
open Found.Pnp2412 (scHead)

def ltP (xB : Nat) : List Ins := [Ins.pop 96 2 1 1, Ins.pop 62 xB 0 0, Ins.pop 62 3 2 2]

theorem lt_run (prog : List Ins) (o xB : Nat) (hf : Frag prog o (ltP xB)) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (l : List Bool) (t N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y -> y 96 = l -> y 62 = tr t ->
    match Nat.ble l.length t with
    | true => Exists fun M => Exists fun z => M <= N + (2 * l.length + t + 2) /\ Runs prog M o0 x0 (o + 3) z /\
        z 96 = [] /\ z 62 = [] /\ (forall j, Nat.beq j 96 = false -> Nat.beq j 62 = false -> z j = y j)
    | false => Exists fun M => Exists fun z => M <= N + (2 * t + 2) /\ Runs prog M o0 x0 (o + xB) z
  | [], t, N, y, h, y96, y62 => by
    have fc : Frag prog (o + 2) (clr 62) := frag_mid prog o [Ins.pop 96 2 1 1, Ins.pop 62 xB 0 0] (clr 62) [] hf
    have r1 := runs_seq _ _ _ _ _ _ _ _ _ h
      (Found.Pnp70.run1_pop_nil prog o 96 (o + 2) (o + 1) (o + 1) (hf 0 _ rfl) y y96)
    have r2 := Found.Pnp2349.clr_after prog _ o0 x0 (o + 2) y r1 62 fc
    rw [y62, tr_len] at r2
    show Exists fun M => Exists fun z => M <= N + (2 * 0 + t + 2) /\ Runs prog M o0 x0 (o + 3) z /\
        z 96 = [] /\ z 62 = [] /\ (forall j, Nat.beq j 96 = false -> Nat.beq j 62 = false -> z j = y j)
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro r2 (And.intro ?_ (And.intro (upd_same _ _ _) ?_)))))
    · have e : N + (2 * 0 + t + 2) = N + 1 + (t + 1) := by lib_nat
      rw [e]
      exact Nat.le_refl _
    · rw [upd_other _ 62 96 _ rfl, y96]
    · intro j _ b
      rw [upd_other _ 62 j _ b]
  | b :: l, t, N, y, h, y96, y62 => by
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 o y h 96 (o + 2) (o + 1) (o + 1) (hf 0 _ rfl) b l y96
    have e1 : Found.Pnp70.bsel b (o + 1) (o + 1) = o + 1 := by cases b <;> rfl
    rw [e1] at r1
    have z62 : upd y 96 l 62 = tr t := by rw [upd_other _ 96 62 _ rfl, y62]
    cases t with
    | zero =>
      have r2 := runs_seq _ _ _ _ _ _ _ _ _ r1
        (Found.Pnp70.run1_pop_nil prog (o + 1) 62 (o + xB) o o (hf 1 _ rfl) _ z62)
      show Exists fun M => Exists fun z => M <= N + (2 * 0 + 2) /\ Runs prog M o0 x0 (o + xB) z
      exact Exists.intro _ (Exists.intro _ (And.intro (Nat.le_refl _) r2))
    | succ t' =>
      have r2 := Found.Pnp2345.pop_after prog _ o0 x0 (o + 1) _ r1 62 (o + xB) o o (hf 1 _ rfl) true (tr t') z62
      have e2 : Found.Pnp70.bsel true o o = o + 0 := rfl
      rw [e2] at r2
      have ih := lt_run prog o xB hf o0 x0 l t' _ _ r2 (by rw [upd_other _ 62 96 _ rfl, upd_same])
        (upd_same _ _ _)
      show match Nat.ble l.length t' with
        | true => Exists fun M => Exists fun z => M <= N + (2 * (l.length + 1) + (t' + 1) + 2) /\
            Runs prog M o0 x0 (o + 3) z /\ z 96 = [] /\ z 62 = [] /\
            (forall j, Nat.beq j 96 = false -> Nat.beq j 62 = false -> z j = y j)
        | false => Exists fun M => Exists fun z => M <= N + (2 * (t' + 1) + 2) /\ Runs prog M o0 x0 (o + xB) z
      cases hb : Nat.ble l.length t' with
      | false =>
        rw [hb] at ih
        obtain ⟨M, z, bz, rz⟩ := ih
        refine Exists.intro M (Exists.intro z (And.intro ?_ rz))
        have e : N + (2 * (t' + 1) + 2) = N + 1 + 1 + (2 * t' + 2) := by lib_nat
        rw [e]
        exact bz
      | true =>
        rw [hb] at ih
        obtain ⟨M, z, bz, rz, z96, z62', fz⟩ := ih
        refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro z96 (And.intro z62' ?_)))))
        · have e : N + (2 * (l.length + 1) + (t' + 1) + 2) = N + 1 + 1 + (2 * l.length + t' + 2) + 1 := by lib_nat
          rw [e]
          exact Nat.le_succ_of_le bz
        · intro j a c
          rw [fz j a c, upd_other _ 62 j _ c, upd_other _ 96 j _ a]

theorem app_assocI : forall (a b c : List Ins), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | i :: a, b, c => congrArg (List.cons i) (app_assocI a b c)

def P2 (k : Nat) : Nat := 300 + 26 * (k + 1)

def ENDs (k : Nat) : Nat := P2 k + (uP k).length + 1

def scA (k : Nat) : List Ins :=
  scHead 251 ++ ([Ins.jmp 299] ++ ((mvallP 62 92).map (shift 120) ++ ((dupP 92 62 94 95).map (shift 125) ++
    ((dupP 90 96 94 95).map (shift 142) ++ ((ltP 136).map (shift 159) ++ ((dupP 90 96 94 95).map (shift 162) ++
    ((mvallP 96 113).map (shift 179) ++ ((dupP 91 113 94 95).map (shift 184) ++
    ([Ins.jmp (P2 k), Ins.pop 116 203 203 293] ++ ((clrAll 100 80).map (shift 203) ++ (incP.map (shift 283) ++
    [Ins.jmp 125, Ins.push 16 true, Ins.jmp (ENDs k), Ins.push 16 false, Ins.jmp (ENDs k), Ins.push 16 false,
      Ins.jmp (ENDs k)])))))))))))

def scP (k : Nat) : List Ins :=
  scA k ++ ((powP (k + 1)).map (shift 299) ++ ([Ins.jmp 120] ++ ((relocP 100 (uP k)).map (shift (P2 k)) ++
    [Ins.jmp 202])))

set_option maxRecDepth 20000 in
theorem scA_len (k : Nat) : (scA k).length = 299 := rfl

theorem sc_len (k : Nat) : (scP k).length = ENDs k := by
  show (scA k ++ ((powP (k + 1)).map (shift 299) ++ ([Ins.jmp 120] ++ ((relocP 100 (uP k)).map (shift (P2 k)) ++
    [Ins.jmp 202])))).length = P2 k + (uP k).length + 1
  rw [len_appG, len_appG, len_appG, len_appG, len_mapG, len_mapG, pow_len, scA_len, Found.Pnp69.relocP_len]
  show 299 + (26 * (k + 1) + (1 + ((uP k).length + 1))) = 300 + 26 * (k + 1) + (uP k).length + 1
  lib_nat

theorem f_pow (k : Nat) : Frag (scP k) 299 (powP (k + 1)) := by
  have h := frag_mid2 (scP k) 0 299 (scA k) (powP (k + 1)) _ (Found.Pnp59.frag_self (scP k)) (scA_len k)
  rw [Nat.zero_add] at h
  exact h

theorem f_call (k : Nat) : Frag (scP k) (P2 k) (relocP 100 (uP k)) := by
  have hl : (scA k ++ ((powP (k + 1)).map (shift 299) ++ [Ins.jmp 120])).length = P2 k := by
    rw [len_appG, len_appG, len_mapG, pow_len, scA_len]
    show 299 + (26 * (k + 1) + 1) = 300 + 26 * (k + 1)
    lib_nat
  have hf : Frag (scP k) 0 ((scA k ++ ((powP (k + 1)).map (shift 299) ++ [Ins.jmp 120])) ++
      ((relocP 100 (uP k)).map (shift (P2 k)) ++ [Ins.jmp 202])) := by
    have e : scP k = (scA k ++ ((powP (k + 1)).map (shift 299) ++ [Ins.jmp 120])) ++
        ((relocP 100 (uP k)).map (shift (P2 k)) ++ [Ins.jmp 202]) := by
      show scA k ++ ((powP (k + 1)).map (shift 299) ++ ([Ins.jmp 120] ++ ((relocP 100 (uP k)).map (shift (P2 k)) ++
        [Ins.jmp 202]))) = _
      rw [app_assocI, app_assocI]
    rw [← e]
    exact Found.Pnp59.frag_self (scP k)
  have h := frag_mid2 (scP k) 0 (P2 k) _ (relocP 100 (uP k)) [Ins.jmp 202] hf hl
  rw [Nat.zero_add] at h
  exact h

theorem at_ret1 (k : Nat) : nthI (scP k) (299 + 26 * (k + 1)) = some (Ins.jmp 120) := by
  have e : 299 + 26 * (k + 1) = (scA k).length + (((powP (k + 1)).map (shift 299)).length + 0) := by
    rw [len_mapG, pow_len, scA_len]
    rfl
  rw [e]
  show nthI (scA k ++ ((powP (k + 1)).map (shift 299) ++ ([Ins.jmp 120] ++ ((relocP 100 (uP k)).map (shift (P2 k)) ++
    [Ins.jmp 202])))) _ = _
  rw [Found.Pnp2342.nthI_app_right, Found.Pnp2342.nthI_app_right]
  rfl

theorem at_ret2 (k : Nat) : nthI (scP k) (P2 k + (uP k).length) = some (Ins.jmp 202) := by
  have e : P2 k + (uP k).length = (scA k).length + (((powP (k + 1)).map (shift 299)).length +
      ([Ins.jmp 120].length + (((relocP 100 (uP k)).map (shift (P2 k))).length + 0))) := by
    rw [len_mapG, len_mapG, pow_len, scA_len, Found.Pnp69.relocP_len]
    show 300 + 26 * (k + 1) + (uP k).length = 299 + (26 * (k + 1) + (1 + ((uP k).length + 0)))
    lib_nat
  rw [e]
  show nthI (scA k ++ ((powP (k + 1)).map (shift 299) ++ ([Ins.jmp 120] ++ ((relocP 100 (uP k)).map (shift (P2 k)) ++
    [Ins.jmp 202])))) _ = _
  rw [Found.Pnp2342.nthI_app_right, Found.Pnp2342.nthI_app_right, Found.Pnp2342.nthI_app_right,
    Found.Pnp2342.nthI_app_right]
  rfl

end Found.Pnp2414

#print axioms Found.Pnp2414.lt_run
#print axioms Found.Pnp2414.app_assocI
#print axioms Found.Pnp2414.scA_len
#print axioms Found.Pnp2414.sc_len
#print axioms Found.Pnp2414.f_pow
#print axioms Found.Pnp2414.f_call
#print axioms Found.Pnp2414.at_ret1
#print axioms Found.Pnp2414.at_ret2
