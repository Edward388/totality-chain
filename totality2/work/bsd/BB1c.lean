/-
  bsd/BB1c.lean — T39 goal BB-1c (the trace of E32 at the inert primes, bridge to the fixed statement): for
  E32 : y^2 = x^3 - x (bsd/BB1Stmt) and every prime p = 3 (mod 4),
      a_p(E32) = p - cntMod E32 p = 0                                           (ap32_inert : Ap32Inert)
  from the finite-field count #{(x, y) : y^2 = x^3 - x} = p of bsd/CMLegSum.cm_count. Steps:
    range_eq        List.range n = rng n (lib/Sum)
    cntL_congr, cnt2_congr, cntL_int, cnt2_int     counts as indicator sums over Int
    cnt_e32         cntMod E32 (k m + 1) = k m + 1 for p = k m + 1 prime with m + 1 odd
    p_form          p % 4 = 3 gives p = 4 q + 3 (hand remainder md, bsd/DvdBMd.mod_md)
    ap32_inert      the statement Ap32Inert
  Lean 4 core plus bsd/CntFold, bsd/CntZN, bsd/CMLegSum. Proofs by hand.
-/
import bsd.CntFold
import bsd.CntZN
import bsd.CMLegSum

namespace BB1c
open Open.BSDF DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt CntFold CntZN BB1Stmt

theorem app_assoc {A : Type} : ∀ (l m r : List A), (l ++ m) ++ r = l ++ (m ++ r)
  | [], _, _ => rfl
  | a :: l, m, r => congrArg (List.cons a) (app_assoc l m r)

theorem loop_eq : ∀ (n : Nat) (acc : List Nat), List.range.loop n acc = rng n ++ acc
  | 0, _ => rfl
  | n + 1, acc => by
    show List.range.loop n (n :: acc) = (rng n ++ [n]) ++ acc
    rw [loop_eq n (n :: acc), app_assoc]
    rfl

theorem app_nil {A : Type} : ∀ (l : List A), l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (app_nil l)

/-- **List.range n = rng n.** -/
theorem range_eq (n : Nat) : List.range n = rng n := by
  show List.range.loop n [] = rng n
  rw [loop_eq, app_nil]

theorem len_app {A : Type} : ∀ (l m : List A), (l ++ m).length = l.length + m.length
  | [], m => by
    show m.length = 0 + m.length
    lib_nat
  | _ :: l, m => by
    show (l ++ m).length + 1 = (l.length + 1) + m.length
    rw [len_app l m]
    lib_nat

theorem len_rng : ∀ n, (rng n).length = n
  | 0 => rfl
  | n + 1 => by
    show (rng n ++ [n]).length = n + 1
    rw [len_app, len_rng n]
    rfl

theorem len_map {A B : Type} (f : A → B) : ∀ (l : List A), (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

theorem cntL_congr (c d : Nat → Bool) (h : ∀ y, c y = d y) : ∀ l, cntL c l = cntL d l
  | [] => rfl
  | y :: l => by
    show cond (c y) 1 0 + cntL c l = cond (d y) 1 0 + cntL d l
    rw [h y, cntL_congr c d h l]

theorem cnt2_congr (c d : Nat → Nat → Bool) (h : ∀ x y, c x y = d x y) (ys : List Nat) :
    ∀ l, cnt2 c ys l = cnt2 d ys l
  | [] => rfl
  | x :: l => by
    show cntL (c x) ys + cnt2 c ys l = cntL (d x) ys + cnt2 d ys l
    rw [cntL_congr (c x) (d x) (h x) ys, cnt2_congr c d h ys l]

theorem cond_int (b : Bool) : Int.ofNat (cond b 1 0) = indK ZK b := by
  cases b <;> rfl

theorem cntL_int (c : Nat → Bool) : ∀ l, Int.ofNat (cntL c l) = sum ZK (fun y => indK ZK (c y)) l
  | [] => rfl
  | y :: l => by
    show Int.ofNat (cond (c y) 1 0) + Int.ofNat (cntL c l) = ZK.add (indK ZK (c y)) (sum ZK (fun y => indK ZK (c y)) l)
    rw [cond_int, cntL_int c l]
    rfl

theorem cnt2_int (c : Nat → Nat → Bool) (ys : List Nat) :
    ∀ l, Int.ofNat (cnt2 c ys l) = sum ZK (fun x => sum ZK (fun y => indK ZK (c x y)) ys) l
  | [] => rfl
  | x :: l => by
    show Int.ofNat (cntL (c x) ys) + Int.ofNat (cnt2 c ys l)
      = ZK.add (sum ZK (fun y => indK ZK (c x y)) ys) (sum ZK (fun x => sum ZK (fun y => indK ZK (c x y)) ys) l)
    rw [cntL_int, cnt2_int c ys l]
    rfl

theorem fc_eq (m : Nat) (u : ZN (k m)) : CMLegSum.fcm m u = fc (k m) u := rfl

/-- **The count of E32 at an inert prime.** -/
theorem cnt_e32 (m j : Nat) (hp : Prime1 (k m)) (hm : m + 1 = 2 * j + 1) :
    Int.ofNat (cntMod e32 (k m + 1)) = Int.ofNat (k m + 1) := by
  rw [cnt_mod, range_eq,
    cnt2_congr _ (fun x y => decide ((znR (k m)).mul (mk (k m) y) (mk (k m) y) = fc (k m) (mk (k m) x)))
      (fun x y => pt_zn (k m) x y) (rng (k m + 1)) (rng (k m + 1)),
    cnt2_int]
  have e := CMLegSum.cm_count m hp j hm
  rw [show (allZN m).length = k m + 1 by
    show ((rng (k m + 1)).map (mk (k m))).length = k m + 1
    rw [len_map, len_rng]] at e
  have s1 : sum ZK (fun x => sum ZK (fun y => indK ZK (decide ((znR (k m)).mul y y = CMLegSum.fcm m x))) (allZN m))
      (allZN m) = sum ZK (fun x => sum ZK (fun y => indK ZK
        (decide ((znR (k m)).mul (mk (k m) y) (mk (k m) y) = fc (k m) (mk (k m) x)))) (rng (k m + 1)))
        (rng (k m + 1)) := by
    show sum ZK _ ((rng (k m + 1)).map (mk (k m))) = _
    rw [sum_map]
    apply sum_ext
    intro x
    show sum ZK _ ((rng (k m + 1)).map (mk (k m))) = _
    rw [sum_map]
    rfl
  rw [← s1, e]
  rfl

/-- **p % 4 = 3 gives p = 4 q + 3.** -/
theorem p_form (p : Nat) (h : p % 4 = 3) : p = 4 * dv 4 p + 3 := by
  have e := spec 4 p
  rw [← DvdBMd.mod_md 4 (Nat.succ_le_succ (Nat.zero_le 3)) p, h] at e
  exact e

theorem pow_one' (p : Nat) : p ^ 1 = p := by
  show 1 * p = p
  lib_nat

/-- **a_p(E32) = 0 at every prime p = 3 (mod 4).** -/
theorem ap32_inert : BB1Stmt.Ap32Inert := fun p hp h4 => by
  have hf := p_form p h4
  generalize dv 4 p = q at hf
  have hk : p = 2 * (2 * q + 1) + 1 := hf.trans (by lib_nat)
  subst hk
  have h1 : Prime1 (k (2 * q)) := fun d hd => hp.2 d hd
  have c := cnt_e32 (2 * q) q h1 rfl
  show Int.ofNat (2 * (2 * q + 1) + 1) - Int.ofNat (cntMod e32 ((2 * (2 * q + 1) + 1) ^ 1)) = 0
  rw [pow_one']
  rw [show Int.ofNat (cntMod e32 (2 * (2 * q + 1) + 1)) = Int.ofNat (2 * (2 * q + 1) + 1) from c]
  generalize Int.ofNat (2 * (2 * q + 1) + 1) = z
  show z - z = 0
  lib_int

end BB1c

#print axioms BB1c.app_assoc
#print axioms BB1c.loop_eq
#print axioms BB1c.app_nil
#print axioms BB1c.range_eq
#print axioms BB1c.len_app
#print axioms BB1c.len_rng
#print axioms BB1c.len_map
#print axioms BB1c.cntL_congr
#print axioms BB1c.cnt2_congr
#print axioms BB1c.cond_int
#print axioms BB1c.cntL_int
#print axioms BB1c.cnt2_int
#print axioms BB1c.fc_eq
#print axioms BB1c.cnt_e32
#print axioms BB1c.p_form
#print axioms BB1c.pow_one'
#print axioms BB1c.ap32_inert
