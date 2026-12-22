/-
  T330 piece 2398. found/Pnp2398 -- the front stage of the universal verifier (cell 3, step (S0')).

  frontP k xB = frontA ++ powP (k + 1) ++ frontB xB. frontA (23 instructions): UNENC 13 -> 40 reads z only (13 = w'),
  COPY 40 -> 75, 76 and MVALL 76 -> 40 keep z, cntL counts |z| into 61, and 62 := 1^1. powP (k + 1) (Pnp2391) makes
  the clock 62 = 1^(|z|^(k+1)). frontB xB (22 instructions): the lazy length test lzP xB (Pnp2396), CLEAR 61, and reP
  (Pnp2397) puts 13 = enc z w' back. front_run: started on 13 = enc z w' with 40, 60-65, 75, 76 empty, the run
  follows Nat.ble |w'| (|z|^(k+1)): true ends at o + 45 + 26 (k + 1) with 13 = enc z w' and the scratch registers
  empty, false goes to the reject exit; both within 19|z| + 14 + powB (k+1) 1 |z| + 7 |z|^(k+1) steps, whatever the
  length of w'.
    * len_appG, len_mapG, pow_len, frag_mid2, frontA, frontB, frontP, fr_b, fr_c, front_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2397
import lib.Semi

namespace Found.Pnp2398

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len)
open Found.Pnp4 (enc)
open Found.Pnp71 (unencP)
open Found.Pnp77 (clr)
open Found.Pnp78 (copyP)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2349 (clr_after)
open Found.Pnp2352 (rev_rev)
open Found.Pnp2360 (app_nil2)
open Found.Pnp2377 (mv_step push_step)
open Found.Pnp2389 (len_rev zadd)
open Found.Pnp2390 (copy_step)
open Found.Pnp2391 (powP powB pow_run)
open Found.Pnp2393 (cntL cnt_run)
open Found.Pnp2396 (lzP lz_run)
open Found.Pnp2397 (unenc_z reP re_run)

theorem len_appG {a : Type} (B : List a) : forall A : List a, (A ++ B).length = A.length + B.length
  | [] => (Nat.zero_add _).symm
  | _ :: A => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_appG B A]
    lib_nat

theorem len_mapG {a b : Type} (f : a -> b) : forall l : List a, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => by
    show (l.map f).length + 1 = l.length + 1
    rw [len_mapG f l]

theorem pow_len : forall k : Nat, (powP k).length = 26 * k
  | 0 => rfl
  | k + 1 => by
    show (Found.Pnp2391.powStep ++ ((powP k).map (shift 26) ++ [])).length = 26 * (k + 1)
    rw [len_appG, len_appG, len_mapG, pow_len k]
    show 26 + (26 * k + 0) = 26 * (k + 1)
    lib_nat

theorem frag_mid2 (prog : List Ins) (o a : Nat) (pre S post : List Ins)
    (hf : Frag prog o (pre ++ (S.map (shift a) ++ post))) (hl : pre.length = a) : Frag prog (o + a) S := by
  subst hl
  exact frag_mid prog o pre S post hf

def frontA : List Ins :=
  unencP 13 40 ++ ((copyP 40 75 76).map (shift 7) ++ ((mvallP 76 40).map (shift 14) ++ (cntL.map (shift 19) ++
    [Ins.push 62 true])))

def frontB (xB : Nat) : List Ins := lzP xB ++ ((clr 61).map (shift 12) ++ (reP.map (shift 13) ++ []))

def frontP (k xB : Nat) : List Ins :=
  frontA ++ ((powP (k + 1)).map (shift 23) ++ ((frontB xB).map (shift (23 + 26 * (k + 1))) ++ []))

theorem fr_b (N M1 M4 M6 M7 M9 n P t : Nat) (h1 : M1 <= N + 4 * n + 2) (h4 : M4 <= M1 + (4 * n + 1) + (3 * n + 1) +
    3 * n + 1) (h6 : M6 <= M4 + 1 + P) (h7 : M7 <= M6 + 7 * t + 4) (h9 : M9 <= M7 + (n + 1) + (4 * n + 3)) :
    M9 <= N + (19 * n + 14 + P + 7 * t) := by
  have a4 : M4 <= N + 4 * n + 2 + (4 * n + 1) + (3 * n + 1) + 3 * n + 1 :=
    Nat.le_trans h4 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
      _) _)
  have a6 := Nat.le_trans h6 (Nat.add_le_add_right (Nat.add_le_add_right a4 1) P)
  have a7 := Nat.le_trans h7 (Nat.add_le_add_right (Nat.add_le_add_right a6 (7 * t)) 4)
  have a9 := Nat.le_trans h9 (Nat.add_le_add_right (Nat.add_le_add_right a7 (n + 1)) (4 * n + 3))
  have e : N + (19 * n + 14 + P + 7 * t) = N + 4 * n + 2 + (4 * n + 1) + (3 * n + 1) + 3 * n + 1 + 1 + P + 7 * t +
      4 + (n + 1) + (4 * n + 3) := by lib_nat
  rw [e]
  exact a9

theorem fr_c (N M1 M4 M6 M7 n P t : Nat) (h1 : M1 <= N + 4 * n + 2) (h4 : M4 <= M1 + (4 * n + 1) + (3 * n + 1) +
    3 * n + 1) (h6 : M6 <= M4 + 1 + P) (h7 : M7 <= M6 + 7 * t + 4) :
    M7 <= N + (19 * n + 14 + P + 7 * t) := by
  have h := fr_b N M1 M4 M6 M7 (M7 + (n + 1) + (4 * n + 3)) n P t h1 h4 h6 h7 (Nat.le_refl _)
  have q : M7 <= M7 + (n + 1) + (4 * n + 3) := Nat.le_trans (Nat.le_add_right M7 (n + 1)) (Nat.le_add_right _ _)
  exact Nat.le_trans q h

theorem front_run (prog : List Ins) (o k xB : Nat) (hf : Frag prog o (frontP k xB)) (z w' : List Bool) (N o0 : Nat)
    (x0 y : Nat -> List Bool) (h : Runs prog N o0 x0 o y) (y13 : y 13 = enc z w') (y40 : y 40 = []) (y60 : y 60 = [])
    (y61 : y 61 = []) (y62 : y 62 = []) (y63 : y 63 = []) (y64 : y 64 = []) (y65 : y 65 = []) (y75 : y 75 = [])
    (y76 : y 76 = []) :
    match Nat.ble w'.length (1 * z.length ^ (k + 1)) with
    | true => Exists fun M => Exists fun y' => M <= N + (19 * z.length + 14 + powB (k + 1) 1 z.length +
        7 * (1 * z.length ^ (k + 1))) /\ Runs prog M o0 x0 (o + (45 + 26 * (k + 1))) y' /\ y' 13 = enc z w' /\
        y' 40 = [] /\ y' 60 = [] /\ y' 61 = [] /\ y' 62 = [] /\ y' 63 = [] /\ y' 64 = [] /\ y' 65 = [] /\ y' 75 = [] /\
        y' 76 = [] /\ (forall j, memN j [13, 40, 60, 61, 62, 63, 64, 65, 75, 76] = false -> y' j = y j)
    | false => Exists fun M => Exists fun y' => M <= N + (19 * z.length + 14 + powB (k + 1) 1 z.length +
        7 * (1 * z.length ^ (k + 1))) /\ Runs prog M o0 x0 (o + 23 + 26 * (k + 1) + xB) y' /\
        (forall j, memN j [13, 40, 60, 61, 62, 63, 64, 65, 75, 76] = false -> y' j = y j) := by
  have fA : Frag prog o frontA := frag_pre prog o _ _ hf
  have f0 : Frag prog o (unencP 13 40) := frag_pre prog o _ _ fA
  have f7 : Frag prog (o + 7) (copyP 40 75 76) := frag_mid prog o (unencP 13 40) (copyP 40 75 76) _ fA
  have f14 : Frag prog (o + 14) (mvallP 76 40) :=
    frag_mid prog o (unencP 13 40 ++ (copyP 40 75 76).map (shift 7)) (mvallP 76 40) _ fA
  have f19 : Frag prog (o + 19) cntL :=
    frag_mid prog o (unencP 13 40 ++ ((copyP 40 75 76).map (shift 7) ++ (mvallP 76 40).map (shift 14))) cntL _ fA
  have fp : Frag prog (o + 23) (powP (k + 1)) := frag_mid prog o frontA (powP (k + 1)) _ hf
  have hl : (frontA ++ (powP (k + 1)).map (shift 23)).length = 23 + 26 * (k + 1) := by
    rw [len_appG, len_mapG, pow_len]
    rfl
  have fB0 : Frag prog (o + (23 + 26 * (k + 1))) (frontB xB) :=
    frag_mid2 prog o _ (frontA ++ (powP (k + 1)).map (shift 23)) (frontB xB) [] hf hl
  have eo : o + (23 + 26 * (k + 1)) = o + 23 + 26 * (k + 1) := by lib_nat
  rw [eo] at fB0
  have fl : Frag prog (o + 23 + 26 * (k + 1)) (lzP xB) := frag_pre prog _ _ _ fB0
  have fc : Frag prog (o + 23 + 26 * (k + 1) + 12) (clr 61) := frag_mid prog _ (lzP xB) (clr 61) _ fB0
  have fr : Frag prog (o + 23 + 26 * (k + 1) + 13) reP :=
    frag_mid prog _ (lzP xB ++ (clr 61).map (shift 12)) reP _ fB0
  obtain ⟨M1, y1, b1, r1, a13, a40, f1⟩ := unenc_z prog o f0 w' o0 x0 z [] N y h y13 y40
  obtain ⟨y2, r2, c40, c75, c76, f2⟩ := copy_step prog M1 o0 x0 (o + 7) y1 r1 40 75 76 f7 rfl rfl rfl
  have l40 : (y1 40).length = z.length := by
    rw [a40, len_rev]
    rfl
  rw [l40] at r2
  have v75 : y1 75 = [] := by rw [f1 75 rfl rfl, y75]
  have v76 : y1 76 = [] := by rw [f1 76 rfl rfl, y76]
  obtain ⟨y3, r3, d76, d40, f3⟩ := mv_step prog _ o0 x0 (o + 7 + 7) y2 r2 76 40 f14 rfl
  have l76 : (y2 76).length = z.length := by
    rw [c76, v76, len_rev, l40]
    rfl
  rw [l76] at r3
  have w61 : y3 61 = tr 0 := by
    rw [f3 61 rfl rfl, f2 61 rfl rfl rfl, f1 61 rfl rfl, y61]
    rfl
  have w75 : y3 75 = revApp (y1 40) [] := by rw [f3 75 rfl rfl, c75, v75]
  obtain ⟨M4, y4, b4, r4, e75, e61, f4⟩ := cnt_run prog (o + 19) f19 o0 x0 (y3 75) 0 _ y3 r3 rfl w61
  have l75 : (y3 75).length = z.length := by
    rw [w75, len_rev, l40]
    rfl
  rw [l75] at b4 e61
  rw [zadd] at e61
  obtain ⟨y5, r5, g62, f5⟩ := push_step prog M4 o0 x0 (o + 19 + 3) y4 r4 62 true (hf 22 _ rfl)
  have u60 : y5 60 = [] := by
    rw [f5 60 rfl, f4 60 rfl rfl, f3 60 rfl rfl, f2 60 rfl rfl rfl, f1 60 rfl rfl, y60]
  have u61 : y5 61 = tr z.length := by rw [f5 61 rfl, e61]
  have u62 : y5 62 = tr 1 := by
    rw [g62, f4 62 rfl rfl, f3 62 rfl rfl, f2 62 rfl rfl rfl, f1 62 rfl rfl, y62]
    rfl
  have u63 : y5 63 = [] := by
    rw [f5 63 rfl, f4 63 rfl rfl, f3 63 rfl rfl, f2 63 rfl rfl rfl, f1 63 rfl rfl, y63]
  have u64 : y5 64 = [] := by
    rw [f5 64 rfl, f4 64 rfl rfl, f3 64 rfl rfl, f2 64 rfl rfl rfl, f1 64 rfl rfl, y64]
  obtain ⟨M6, y6, b6, r6, h60, h61, h62, h63, h64, f6⟩ :=
    pow_run z.length o0 x0 prog (k + 1) (o + 23) fp 1 (M4 + 1) y5 r5 u60 u61 u62 u63 u64
  have u13 : y6 13 = w' := by
    rw [f6 13 rfl, f5 13 rfl, f4 13 rfl rfl, f3 13 rfl rfl, f2 13 rfl rfl rfl, a13]
  have u65 : y6 65 = [] := by
    rw [f6 65 rfl, f5 65 rfl, f4 65 rfl rfl, f3 65 rfl rfl, f2 65 rfl rfl rfl, f1 65 rfl rfl, y65]
  have lz := lz_run prog (o + 23 + 26 * (k + 1)) xB fl w' (1 * z.length ^ (k + 1)) M6 o0 x0 y6 r6 u13 h62 u65
  have h4 : M4 <= M1 + (4 * z.length + 1) + (3 * z.length + 1) + 3 * z.length + 1 := b4
  cases hb : Nat.ble w'.length (1 * z.length ^ (k + 1)) with
  | false =>
    rw [hb] at lz
    obtain ⟨M7, y7, b7, r7, f7'⟩ := lz
    have fr : forall j, memN j [13, 40, 60, 61, 62, 63, 64, 65, 75, 76] = false -> y7 j = y j := by
      intro j hj
      have q0 := memN_false j 13 _ hj
      have q1 := memN_false j 40 _ q0.2
      have q2 := memN_false j 60 _ q1.2
      have q3 := memN_false j 61 _ q2.2
      have q4 := memN_false j 62 _ q3.2
      have q5 := memN_false j 63 _ q4.2
      have q6 := memN_false j 64 _ q5.2
      have q7 := memN_false j 65 _ q6.2
      have q8 := memN_false j 75 _ q7.2
      have q9 := memN_false j 76 _ q8.2
      have m3 : memN j [13, 62, 65] = false := by
        show (Nat.beq j 13 || (Nat.beq j 62 || (Nat.beq j 65 || false))) = false
        rw [q0.1, q4.1, q7.1]
        rfl
      have m5 : memN j [60, 61, 62, 63, 64] = false := by
        show (Nat.beq j 60 || (Nat.beq j 61 || (Nat.beq j 62 || (Nat.beq j 63 || (Nat.beq j 64 || false))))) = false
        rw [q2.1, q3.1, q4.1, q5.1, q6.1]
        rfl
      rw [f7' j m3, f6 j m5, f5 j q4.1, f4 j q8.1 q3.1, f3 j q9.1 q1.1, f2 j q1.1 q8.1 q9.1, f1 j q0.1 q1.1]
    exact Exists.intro M7 (Exists.intro y7 (And.intro (fr_c N M1 M4 M6 M7 z.length (powB (k + 1) 1 z.length)
      (1 * z.length ^ (k + 1)) b1 h4 b6 b7) (And.intro r7 fr)))
  | true =>
    rw [hb] at lz
    obtain ⟨M7, y7, b7, r7, i13, i62, i65, f7'⟩ := lz
    have r8 := clr_after prog M7 o0 x0 (o + 23 + 26 * (k + 1) + 12) y7 r7 61 fc
    have l61 : (y7 61).length = z.length := by rw [f7' 61 rfl, h61, tr_len]
    rw [l61] at r8
    have j40 : upd y7 61 [] 40 = revApp z [] := by
      rw [upd_other _ 61 40 _ rfl, f7' 40 rfl, f6 40 rfl, f5 40 rfl, f4 40 rfl rfl, d40, c76, c40, a40, v76,
        rev_rev, app_nil2]
      rfl
    have j13 : upd y7 61 [] 13 = w' := by rw [upd_other _ 61 13 _ rfl, i13]
    obtain ⟨M9, y9, b9, r9, k13, k40, f9⟩ := re_run prog _ fr z w' _ o0 x0 _ r8 j40 j13
    have ee : o + 23 + 26 * (k + 1) + 13 + 9 = o + (45 + 26 * (k + 1)) := by lib_nat
    rw [ee] at r9
    refine Exists.intro M9 (Exists.intro y9 (And.intro (fr_b N M1 M4 M6 M7 M9 z.length (powB (k + 1) 1 z.length)
      (1 * z.length ^ (k + 1)) b1 h4 b6 b7 b9) (And.intro r9 (And.intro k13 (And.intro k40 ?_)))))
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ ?_)))))))
    · rw [f9 60 rfl rfl, upd_other _ 61 60 _ rfl, f7' 60 rfl, h60]
    · rw [f9 61 rfl rfl, upd_same]
    · rw [f9 62 rfl rfl, upd_other _ 61 62 _ rfl, i62]
    · rw [f9 63 rfl rfl, upd_other _ 61 63 _ rfl, f7' 63 rfl, h63]
    · rw [f9 64 rfl rfl, upd_other _ 61 64 _ rfl, f7' 64 rfl, h64]
    · rw [f9 65 rfl rfl, upd_other _ 61 65 _ rfl, i65]
    · rw [f9 75 rfl rfl, upd_other _ 61 75 _ rfl, f7' 75 rfl, f6 75 rfl, f5 75 rfl, e75]
    · rw [f9 76 rfl rfl, upd_other _ 61 76 _ rfl, f7' 76 rfl, f6 76 rfl, f5 76 rfl, f4 76 rfl rfl, d76]
    · intro j hj
      have q0 := memN_false j 13 _ hj
      have q1 := memN_false j 40 _ q0.2
      have q2 := memN_false j 60 _ q1.2
      have q3 := memN_false j 61 _ q2.2
      have q4 := memN_false j 62 _ q3.2
      have q5 := memN_false j 63 _ q4.2
      have q6 := memN_false j 64 _ q5.2
      have q7 := memN_false j 65 _ q6.2
      have q8 := memN_false j 75 _ q7.2
      have q9 := memN_false j 76 _ q8.2
      have m3 : memN j [13, 62, 65] = false := by
        show (Nat.beq j 13 || (Nat.beq j 62 || (Nat.beq j 65 || false))) = false
        rw [q0.1, q4.1, q7.1]
        rfl
      have m5 : memN j [60, 61, 62, 63, 64] = false := by
        show (Nat.beq j 60 || (Nat.beq j 61 || (Nat.beq j 62 || (Nat.beq j 63 || (Nat.beq j 64 || false))))) = false
        rw [q2.1, q3.1, q4.1, q5.1, q6.1]
        rfl
      rw [f9 j q0.1 q1.1, upd_other _ 61 j _ q3.1, f7' j m3, f6 j m5, f5 j q4.1, f4 j q8.1 q3.1, f3 j q9.1 q1.1,
        f2 j q1.1 q8.1 q9.1, f1 j q0.1 q1.1]

end Found.Pnp2398

#print axioms Found.Pnp2398.len_appG
#print axioms Found.Pnp2398.len_mapG
#print axioms Found.Pnp2398.pow_len
#print axioms Found.Pnp2398.frag_mid2
#print axioms Found.Pnp2398.fr_b
#print axioms Found.Pnp2398.fr_c
#print axioms Found.Pnp2398.front_run
