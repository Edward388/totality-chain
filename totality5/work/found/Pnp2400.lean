/-
  T330 piece 2400. found/Pnp2400 -- the universal verifier as one program, and its decision (cell 3, step (S0')).

  uB (1108 instructions) is the back part: preP (Pnp2393), takeP 1062 (Pnp2394), codeP 1046 (Pnp2389), inP (Pnp2378),
  coreP (Pnp2370), then [jmp 1108, push 16 false]. The success of coreP jumps over the last instruction; every reject
  exit lands on push 16 false, so the output bit is false whatever register 16 held. uP k = frontP k 1129 (Pnp2398)
  ++ uB; every reject exit of the front lands on the same instruction. uR k z w' is the decision: the length test
  |w'| <= |z|^(k+1), then takeR, then codeR, then vOut of the replay core on the next standard input z ++ [1]
  with the certificate and record read from w'. Lengths and bounds used later: front_len, uB_len, uP_len,
  takeR_len (|c| <= |z|), encP_le (|encP p| <= |c|), uv_le (the core size parameter U <= 4|w'| + 2|z| + 5),
  cb_mono (the core bound is monotone).
    * uB, uP, uR, front_len, uB_len, uP_len, takeR_len, encP_le, uv_le, cb_mono.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2399
import lib.Semi

namespace Found.Pnp2400

set_option autoImplicit false

open Found.Pnp20 (Ins)
open Found.Pnp21 (shift)
open Found.Pnp4 (enc)
open Found.Pnp238 (encP)
open Found.Pnp2338 (rcode len_rcode_le)
open Found.Pnp2372 (nrm nrm_len)
open Found.Pnp2376 (splitE)
open Found.Pnp2377 (split_len1 split_len2 len_enc)
open Found.Pnp2387 (codeR code_sound)
open Found.Pnp2394 (takeR takeN_len)
open Found.Pnp2398 (len_appG len_mapG pow_len frontP)

def uB : List Ins :=
  Found.Pnp2393.preP ++ ((Found.Pnp2394.takeP 1062).map (shift 45) ++ ((Found.Pnp2389.codeP 1046).map (shift 61) ++
    (Found.Pnp2378.inP.map (shift 182) ++ (Found.Pnp2370.coreP.map (shift 242) ++ [Ins.jmp 1108, Ins.push 16 false]))))

def uP (k : Nat) : List Ins := frontP k 1129 ++ (uB.map (shift (45 + 26 * (k + 1))) ++ [])

def uR (k : Nat) (z w' : List Bool) : Bool :=
  match Nat.ble w'.length (1 * z.length ^ (k + 1)) with
  | false => false
  | true => match takeR z with
    | none => false
    | some c => match codeR c with
      | none => false
      | some (p, _) => Found.Pnp2370.vOut p (enc (z ++ [true]) (splitE w').1) (nrm (splitE w').2)

theorem front_len (k xB : Nat) : (frontP k xB).length = 45 + 26 * (k + 1) := by
  show (Found.Pnp2398.frontA ++ ((Found.Pnp2391.powP (k + 1)).map (shift 23) ++
    ((Found.Pnp2398.frontB xB).map (shift (23 + 26 * (k + 1))) ++ []))).length = 45 + 26 * (k + 1)
  rw [len_appG, len_appG, len_appG, len_mapG, len_mapG, pow_len]
  show 23 + (26 * (k + 1) + (22 + 0)) = 45 + 26 * (k + 1)
  lib_nat

set_option maxRecDepth 20000 in
theorem uB_len : uB.length = 1108 := rfl

theorem uP_len (k : Nat) : (uP k).length = 45 + 26 * (k + 1) + 1108 := by
  show (frontP k 1129 ++ (uB.map (shift (45 + 26 * (k + 1))) ++ [])).length = 45 + 26 * (k + 1) + 1108
  rw [len_appG, len_appG, len_mapG, front_len, uB_len]
  rfl

theorem takeR_len (z c : List Bool) (h : takeR z = some c) : c.length <= z.length := by
  obtain ⟨a, t, hs, ht⟩ := Found.Pnp2380.bindU_some z _ _ h
  have l1 := Found.Pnp2389.len_pre (Found.Pnp238.unC a) t
  rw [Found.Pnp2341.lenU, ← hs] at l1
  rw [takeN_len a t c ht]
  exact Nat.le_trans (Nat.le_succ a) l1

theorem encP_le (c r : List Bool) (p : List Ins) (h : codeR c = some (p, r)) : (encP p).length <= c.length := by
  have hc := (code_sound c r p h).1
  rw [hc, len_appG, len_appG]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem uv_le (z w' : List Bool) :
    (nrm (splitE w').2).length + (rcode (nrm (splitE w').2)).length + (enc (z ++ [true]) (splitE w').1).length + 1 <=
      4 * w'.length + 2 * z.length + 5 := by
  have a : (nrm (splitE w').2).length <= w'.length := Nat.le_trans (nrm_len _) (split_len2 _)
  have b : (rcode (nrm (splitE w').2)).length <= w'.length + w'.length :=
    Nat.le_trans (len_rcode_le _) (Nat.add_le_add a a)
  have c : (enc (z ++ [true]) (splitE w').1).length = (z.length + 1) + (z.length + 1) + ((splitE w').1.length + 2) := by
    rw [len_enc, len_appG]
    rfl
  have d : (splitE w').1.length <= w'.length := split_len1 _
  rw [c]
  have s1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b)
    (Nat.add_le_add_left (Nat.add_le_add_right d 2) ((z.length + 1) + (z.length + 1)))) (Nat.le_refl 1)
  have e : 4 * w'.length + 2 * z.length + 5 = w'.length + (w'.length + w'.length) +
      ((z.length + 1) + (z.length + 1) + (w'.length + 2)) + 1 := by lib_nat
  rw [e]
  exact s1

theorem cb_mono (E n U V : Nat) (hE : E <= n) (hU : U <= V) :
    24 * (E + 1) * (E + 1) * U + 68 * (E + 1) * U + 204 * U <= 24 * (n + 1) * (n + 1) * V + 68 * (n + 1) * V + 204 * V :=
  have h1 : E + 1 <= n + 1 := Nat.add_le_add_right hE 1
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 24 h1) h1) hU)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 68 h1) hU)) (Nat.mul_le_mul_left 204 hU)

end Found.Pnp2400

#print axioms Found.Pnp2400.front_len
#print axioms Found.Pnp2400.uB_len
#print axioms Found.Pnp2400.uP_len
#print axioms Found.Pnp2400.takeR_len
#print axioms Found.Pnp2400.encP_le
#print axioms Found.Pnp2400.uv_le
#print axioms Found.Pnp2400.cb_mono
