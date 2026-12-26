/-
  T330 piece 2930. found/Pnp2930 -- cell 3, step C2e-7a: the decider program for one word.
  Fp (341 instructions) is the program the table scan (Pnp2913) calls on each word s of register 14. It pads s with
  the zero word kept on 57 to width W + 1 (z = s ++ 0^k on 30), copies the level list from its master register 50 to
  31 and the counter from 51 to 46 (both masters restored), runs the level loop LP (Pnp2928) and the final comparison
  FIN (Pnp2929). fp_run: Fp ends at 341 with 14 empty, 16 = [xb [T <= fzL 0 Ls (val s)] fl], and every other register
  as it was; at most 6|s| + 7k + 7|encL| + 7|Ls| + 8 + (|Ls|((W + 1)(25 W + 98) + 26) + 1) + (18(W + 1) + 11) steps.
    * len_app', val_pad, fpPre, Fp, fLPf, fFINf, fpb, fp_run.
  CIC dependence: none.
-/
import found.Pnp2929
import lib.Semi
namespace Found.Pnp2930
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp)
open Found.Pnp2879 (RunsI runsI_seq)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (fragAt_head fragAt_skip runsI_fragI)
open Found.Pnp2869 (rep)
open Found.Pnp2873 (bv val)
open Found.Pnp2917 (notL)
open Found.Pnp2918 (mv1_run mv2_run)
open Found.Pnp2920 (rr rr0 lenR app_nil')
open Found.Pnp2925 (rev_rep val_rep0)
open Found.Pnp2928 (Lev GoodAll encL fzL LP lp_run)
open Found.Pnp2929 (FIN fin_run)

theorem len_app' : forall (s t : List Bool), (s ++ t).length = s.length + t.length
  | [], t => (Nat.zero_add _).symm
  | _ :: s, t => by
    show (s ++ t).length + 1 = s.length + 1 + t.length
    rw [len_app' s t, Nat.succ_add]

theorem val_pad (k : Nat) : forall (s : List Bool), val (s ++ rep k false) = val s
  | [] => val_rep0 k
  | b :: s => by
    show bv b + 2 * val (s ++ rep k false) = bv b + 2 * val s
    rw [val_pad k s]

def fpPre : List Ins :=
  [.pop 14 5 1 3, .push 58 false, .jmp 0, .push 58 true, .jmp 0,
   .pop 57 12 6 9, .push 30 false, .push 59 false, .jmp 5, .push 30 true, .push 59 true, .jmp 5,
   .pop 59 17 13 15, .push 57 false, .jmp 12, .push 57 true, .jmp 12,
   .pop 58 22 18 20, .push 30 false, .jmp 17, .push 30 true, .jmp 17,
   .pop 50 29 23 26, .push 31 false, .push 52 false, .jmp 22, .push 31 true, .push 52 true, .jmp 22,
   .pop 52 34 30 32, .push 50 false, .jmp 29, .push 50 true, .jmp 29,
   .pop 51 41 35 38, .push 46 false, .push 60 false, .jmp 34, .push 46 true, .push 60 true, .jmp 34,
   .pop 60 46 42 44, .push 51 false, .jmp 41, .push 51 true, .jmp 41]

/-- **the decider for one word; exit 341.** -/
def Fp : List Ins := fpPre ++ (shiftL 46 LP ++ (shiftL 279 FIN ++ []))

theorem fLPf : Found.Pnp21.Frag Fp 46 LP := by
  have f := fragAt_skip fpPre _ 0 46 LP (fragAt_head 46 LP (shiftL 279 FIN ++ []))
  exact f

theorem fFINf : Found.Pnp21.Frag Fp 279 FIN := by
  have f := fragAt_skip fpPre _ 233 279 FIN (fragAt_skip (shiftL 46 LP) _ 0 279 FIN (fragAt_head 279 FIN []))
  exact f

theorem fpb (a b c d n9 n10 B9 B10 : Nat) (h9 : n9 <= B9) (h10 : n10 <= B10) :
    3 * a + 1 + (4 * b + 1) + (3 * b + 1) + (3 * a + 1) + (4 * c + 1) + (3 * c + 1) + (4 * d + 1) + (3 * d + 1) +
      n9 + n10 <= 6 * a + 7 * b + 7 * c + 7 * d + 8 + B9 + B10 := by
  have e : 3 * a + 1 + (4 * b + 1) + (3 * b + 1) + (3 * a + 1) + (4 * c + 1) + (3 * c + 1) + (4 * d + 1) +
      (3 * d + 1) + B9 + B10 = 6 * a + 7 * b + 7 * c + 7 * d + 8 + B9 + B10 := by lib_nat
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left h9 _) h10) (Nat.le_of_eq e)

/-- **The decider for one word: 16 receives xb [T <= fzL 0 Ls (val s)] fl, all else restored.** -/
theorem fp_run (W k : Nat) (Ls : List Lev) (K T : List Bool) (fl : Bool) (hg : GoodAll W 0 Ls)
    (hK : K.length = Ls.length) (hT : T.length = W + 1) (hTlt : val T < 2 ^ W) (s : List Bool)
    (hw : s.length + k = W + 1) (hs : val s < 2 ^ W) (x : Nat -> List Bool) (h14 : x 14 = s) (h16 : x 16 = [])
    (h50 : x 50 = revApp (encL W Ls []) []) (h51 : x 51 = revApp K []) (h53 : x 53 = [fl])
    (h55 : x 55 = revApp (notL T) []) (h57 : x 57 = rep k false)
    (h21 : x 21 = []) (h22 : x 22 = []) (h23 : x 23 = []) (h24 : x 24 = []) (h25 : x 25 = []) (h26 : x 26 = []) (h27 : x 27 = []) (h29 : x 29 = []) (h30 : x 30 = []) (h31 : x 31 = []) (h32 : x 32 = []) (h33 : x 33 = []) (h34 : x 34 = []) (h35 : x 35 = []) (h36 : x 36 = []) (h37 : x 37 = []) (h38 : x 38 = []) (h39 : x 39 = []) (h40 : x 40 = []) (h41 : x 41 = []) (h42 : x 42 = []) (h43 : x 43 = []) (h44 : x 44 = []) (h45 : x 45 = []) (h46 : x 46 = []) (h52 : x 52 = []) (h56 : x 56 = []) (h58 : x 58 = []) (h59 : x 59 = []) (h60 : x 60 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool =>
      n <= 6 * s.length + 7 * k + 7 * (encL W Ls []).length + 7 * Ls.length + 8 +
        (Ls.length * ((W + 1) * (25 * W + 98) + 26) + 1) + (18 * (W + 1) + 11) /\
      RunsI Fp n 0 x 341 y /\ y 14 = [] /\
      y 16 = [LibAccLayerC.xb (Nat.ble (val T) (fzL 0 Ls (val s))) fl] /\
      (forall i, Nat.beq i 14 = false -> Nat.beq i 16 = false -> y i = x i) := by
  have ⟨y1, q1, a14, a58, o1⟩ := mv1_run Fp 0 14 58 rfl rfl rfl rfl rfl rfl s x h14
  rw [h58] at a58
  have ⟨y2, q2, b57, b30, b59, o2⟩ := mv2_run Fp 5 57 30 59 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (rep k false) y1
    ((o1 57 rfl rfl).trans h57)
  rw [o1 30 rfl rfl, h30] at b30
  rw [o1 59 rfl rfl, h59] at b59
  have ⟨y3, q3, c59, c57, o3⟩ := mv1_run Fp 12 59 57 rfl rfl rfl rfl rfl rfl _ y2 b59
  rw [b57, rr0] at c57
  have ⟨y4, q4, d58, d30, o4⟩ := mv1_run Fp 17 58 30 rfl rfl rfl rfl rfl rfl _ y3
    ((o3 58 rfl rfl).trans ((o2 58 rfl rfl rfl).trans a58))
  have hz4 : y4 30 = s ++ rep k false := by
    rw [d30, o3 30 rfl rfl, b30, rr]
    show s ++ revApp (rep k false) [] = _
    rw [rev_rep, app_nil']
  have ⟨y5, q5, e50, e31, e52, o5⟩ := mv2_run Fp 22 50 31 52 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ y4
    ((o4 50 rfl rfl).trans ((o3 50 rfl rfl).trans ((o2 50 rfl rfl rfl).trans ((o1 50 rfl rfl).trans (h50)))))
  rw [o4 31 rfl rfl, o3 31 rfl rfl, o2 31 rfl rfl rfl, o1 31 rfl rfl, h31, rr0] at e31
  rw [o4 52 rfl rfl, o3 52 rfl rfl, o2 52 rfl rfl rfl, o1 52 rfl rfl, h52, rr0] at e52
  have ⟨y6, q6, f52, f50, o6⟩ := mv1_run Fp 29 52 50 rfl rfl rfl rfl rfl rfl _ y5 e52
  rw [e50] at f50
  have ⟨y7, q7, g51, g46, g60, o7⟩ := mv2_run Fp 34 51 46 60 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ y6
    ((o6 51 rfl rfl).trans ((o5 51 rfl rfl rfl).trans ((o4 51 rfl rfl).trans ((o3 51 rfl rfl).trans ((o2 51 rfl rfl rfl).trans ((o1 51 rfl rfl).trans (h51)))))))
  rw [o6 46 rfl rfl, o5 46 rfl rfl rfl, o4 46 rfl rfl, o3 46 rfl rfl, o2 46 rfl rfl rfl, o1 46 rfl rfl, h46, rr0] at g46
  rw [o6 60 rfl rfl, o5 60 rfl rfl rfl, o4 60 rfl rfl, o3 60 rfl rfl, o2 60 rfl rfl rfl, o1 60 rfl rfl, h60, rr0] at g60
  have ⟨y8, q8, h60', h51', o8⟩ := mv1_run Fp 41 60 51 rfl rfl rfl rfl rfl rfl _ y7 g60
  rw [g51] at h51'
  have hz : (s ++ rep k false).length = W + 1 := by rw [len_app', Found.Pnp2903.len_rep]; exact hw
  have hzl : val (s ++ rep k false) < 2 ^ W := by rw [val_pad]; exact hs
  have ⟨n9, y9, z', hn9, q9, j30, jl, jv, jlt, j31, j46, j21, j22, j23, j24, j25, j26, j27, j29, j32, j33, j34, j35, j36, j38, j39, j40, j41, j42, j43, j44, j45, jO⟩ :=
    lp_run W [] Ls 0 (s ++ rep k false) K y8 hg
      ((o8 31 rfl rfl).trans ((o7 31 rfl rfl rfl).trans ((o6 31 rfl rfl).trans e31)))
      ((o8 30 rfl rfl).trans ((o7 30 rfl rfl rfl).trans ((o6 30 rfl rfl).trans ((o5 30 rfl rfl rfl).trans (hz4))))) hz hzl ((o8 46 rfl rfl).trans g46) hK
        ((o8 21 rfl rfl).trans ((o7 21 rfl rfl rfl).trans ((o6 21 rfl rfl).trans ((o5 21 rfl rfl rfl).trans ((o4 21 rfl rfl).trans ((o3 21 rfl rfl).trans ((o2 21 rfl rfl rfl).trans ((o1 21 rfl rfl).trans (h21)))))))))
        ((o8 22 rfl rfl).trans ((o7 22 rfl rfl rfl).trans ((o6 22 rfl rfl).trans ((o5 22 rfl rfl rfl).trans ((o4 22 rfl rfl).trans ((o3 22 rfl rfl).trans ((o2 22 rfl rfl rfl).trans ((o1 22 rfl rfl).trans (h22)))))))))
        ((o8 23 rfl rfl).trans ((o7 23 rfl rfl rfl).trans ((o6 23 rfl rfl).trans ((o5 23 rfl rfl rfl).trans ((o4 23 rfl rfl).trans ((o3 23 rfl rfl).trans ((o2 23 rfl rfl rfl).trans ((o1 23 rfl rfl).trans (h23)))))))))
        ((o8 24 rfl rfl).trans ((o7 24 rfl rfl rfl).trans ((o6 24 rfl rfl).trans ((o5 24 rfl rfl rfl).trans ((o4 24 rfl rfl).trans ((o3 24 rfl rfl).trans ((o2 24 rfl rfl rfl).trans ((o1 24 rfl rfl).trans (h24)))))))))
        ((o8 25 rfl rfl).trans ((o7 25 rfl rfl rfl).trans ((o6 25 rfl rfl).trans ((o5 25 rfl rfl rfl).trans ((o4 25 rfl rfl).trans ((o3 25 rfl rfl).trans ((o2 25 rfl rfl rfl).trans ((o1 25 rfl rfl).trans (h25)))))))))
        ((o8 26 rfl rfl).trans ((o7 26 rfl rfl rfl).trans ((o6 26 rfl rfl).trans ((o5 26 rfl rfl rfl).trans ((o4 26 rfl rfl).trans ((o3 26 rfl rfl).trans ((o2 26 rfl rfl rfl).trans ((o1 26 rfl rfl).trans (h26)))))))))
        ((o8 27 rfl rfl).trans ((o7 27 rfl rfl rfl).trans ((o6 27 rfl rfl).trans ((o5 27 rfl rfl rfl).trans ((o4 27 rfl rfl).trans ((o3 27 rfl rfl).trans ((o2 27 rfl rfl rfl).trans ((o1 27 rfl rfl).trans (h27)))))))))
        ((o8 29 rfl rfl).trans ((o7 29 rfl rfl rfl).trans ((o6 29 rfl rfl).trans ((o5 29 rfl rfl rfl).trans ((o4 29 rfl rfl).trans ((o3 29 rfl rfl).trans ((o2 29 rfl rfl rfl).trans ((o1 29 rfl rfl).trans (h29)))))))))
        ((o8 32 rfl rfl).trans ((o7 32 rfl rfl rfl).trans ((o6 32 rfl rfl).trans ((o5 32 rfl rfl rfl).trans ((o4 32 rfl rfl).trans ((o3 32 rfl rfl).trans ((o2 32 rfl rfl rfl).trans ((o1 32 rfl rfl).trans (h32)))))))))
        ((o8 33 rfl rfl).trans ((o7 33 rfl rfl rfl).trans ((o6 33 rfl rfl).trans ((o5 33 rfl rfl rfl).trans ((o4 33 rfl rfl).trans ((o3 33 rfl rfl).trans ((o2 33 rfl rfl rfl).trans ((o1 33 rfl rfl).trans (h33)))))))))
        ((o8 34 rfl rfl).trans ((o7 34 rfl rfl rfl).trans ((o6 34 rfl rfl).trans ((o5 34 rfl rfl rfl).trans ((o4 34 rfl rfl).trans ((o3 34 rfl rfl).trans ((o2 34 rfl rfl rfl).trans ((o1 34 rfl rfl).trans (h34)))))))))
        ((o8 35 rfl rfl).trans ((o7 35 rfl rfl rfl).trans ((o6 35 rfl rfl).trans ((o5 35 rfl rfl rfl).trans ((o4 35 rfl rfl).trans ((o3 35 rfl rfl).trans ((o2 35 rfl rfl rfl).trans ((o1 35 rfl rfl).trans (h35)))))))))
        ((o8 36 rfl rfl).trans ((o7 36 rfl rfl rfl).trans ((o6 36 rfl rfl).trans ((o5 36 rfl rfl rfl).trans ((o4 36 rfl rfl).trans ((o3 36 rfl rfl).trans ((o2 36 rfl rfl rfl).trans ((o1 36 rfl rfl).trans (h36)))))))))
        ((o8 38 rfl rfl).trans ((o7 38 rfl rfl rfl).trans ((o6 38 rfl rfl).trans ((o5 38 rfl rfl rfl).trans ((o4 38 rfl rfl).trans ((o3 38 rfl rfl).trans ((o2 38 rfl rfl rfl).trans ((o1 38 rfl rfl).trans (h38)))))))))
        ((o8 39 rfl rfl).trans ((o7 39 rfl rfl rfl).trans ((o6 39 rfl rfl).trans ((o5 39 rfl rfl rfl).trans ((o4 39 rfl rfl).trans ((o3 39 rfl rfl).trans ((o2 39 rfl rfl rfl).trans ((o1 39 rfl rfl).trans (h39)))))))))
        ((o8 40 rfl rfl).trans ((o7 40 rfl rfl rfl).trans ((o6 40 rfl rfl).trans ((o5 40 rfl rfl rfl).trans ((o4 40 rfl rfl).trans ((o3 40 rfl rfl).trans ((o2 40 rfl rfl rfl).trans ((o1 40 rfl rfl).trans (h40)))))))))
        ((o8 41 rfl rfl).trans ((o7 41 rfl rfl rfl).trans ((o6 41 rfl rfl).trans ((o5 41 rfl rfl rfl).trans ((o4 41 rfl rfl).trans ((o3 41 rfl rfl).trans ((o2 41 rfl rfl rfl).trans ((o1 41 rfl rfl).trans (h41)))))))))
        ((o8 42 rfl rfl).trans ((o7 42 rfl rfl rfl).trans ((o6 42 rfl rfl).trans ((o5 42 rfl rfl rfl).trans ((o4 42 rfl rfl).trans ((o3 42 rfl rfl).trans ((o2 42 rfl rfl rfl).trans ((o1 42 rfl rfl).trans (h42)))))))))
        ((o8 43 rfl rfl).trans ((o7 43 rfl rfl rfl).trans ((o6 43 rfl rfl).trans ((o5 43 rfl rfl rfl).trans ((o4 43 rfl rfl).trans ((o3 43 rfl rfl).trans ((o2 43 rfl rfl rfl).trans ((o1 43 rfl rfl).trans (h43)))))))))
        ((o8 44 rfl rfl).trans ((o7 44 rfl rfl rfl).trans ((o6 44 rfl rfl).trans ((o5 44 rfl rfl rfl).trans ((o4 44 rfl rfl).trans ((o3 44 rfl rfl).trans ((o2 44 rfl rfl rfl).trans ((o1 44 rfl rfl).trans (h44)))))))))
        ((o8 45 rfl rfl).trans ((o7 45 rfl rfl rfl).trans ((o6 45 rfl rfl).trans ((o5 45 rfl rfl rfl).trans ((o4 45 rfl rfl).trans ((o3 45 rfl rfl).trans ((o2 45 rfl rfl rfl).trans ((o1 45 rfl rfl).trans (h45)))))))))
  have q9' := runsI_fragI Fp 46 LP fLPf n9 0 233 y8 y9 q9
  have ⟨n10, y10, hn10, q10, k16, k53, k55, k30, k36, k37, k39, k41, k56, kO⟩ :=
    fin_run W z' T fl jl jlt hT hTlt y9 j30 ((jO 55 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((o8 55 rfl rfl).trans ((o7 55 rfl rfl rfl).trans ((o6 55 rfl rfl).trans ((o5 55 rfl rfl rfl).trans ((o4 55 rfl rfl).trans ((o3 55 rfl rfl).trans ((o2 55 rfl rfl rfl).trans ((o1 55 rfl rfl).trans (h55)))))))))) ((jO 53 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((o8 53 rfl rfl).trans ((o7 53 rfl rfl rfl).trans ((o6 53 rfl rfl).trans ((o5 53 rfl rfl rfl).trans ((o4 53 rfl rfl).trans ((o3 53 rfl rfl).trans ((o2 53 rfl rfl rfl).trans ((o1 53 rfl rfl).trans (h53))))))))))
      ((jO 16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((o8 16 rfl rfl).trans ((o7 16 rfl rfl rfl).trans ((o6 16 rfl rfl).trans ((o5 16 rfl rfl rfl).trans ((o4 16 rfl rfl).trans ((o3 16 rfl rfl).trans ((o2 16 rfl rfl rfl).trans ((o1 16 rfl rfl).trans (h16)))))))))) j36 ((jO 37 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((o8 37 rfl rfl).trans ((o7 37 rfl rfl rfl).trans ((o6 37 rfl rfl).trans ((o5 37 rfl rfl rfl).trans ((o4 37 rfl rfl).trans ((o3 37 rfl rfl).trans ((o2 37 rfl rfl rfl).trans ((o1 37 rfl rfl).trans (h37)))))))))) j39 j41 ((jO 56 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((o8 56 rfl rfl).trans ((o7 56 rfl rfl rfl).trans ((o6 56 rfl rfl).trans ((o5 56 rfl rfl rfl).trans ((o4 56 rfl rfl).trans ((o3 56 rfl rfl).trans ((o2 56 rfl rfl rfl).trans ((o1 56 rfl rfl).trans (h56))))))))))
  have q10' := runsI_fragI Fp 279 FIN fFINf n10 0 62 y9 y10 q10
  have all := runsI_seq _ _ _ 0 279 341 x y9 y10
    (runsI_seq _ _ _ 0 46 279 x y8 y9
      (runsI_seq _ _ _ 0 41 46 x y7 y8 (runsI_seq _ _ _ 0 34 41 x y6 y7
        (runsI_seq _ _ _ 0 29 34 x y5 y6 (runsI_seq _ _ _ 0 22 29 x y4 y5
          (runsI_seq _ _ _ 0 17 22 x y3 y4 (runsI_seq _ _ _ 0 12 17 x y2 y3
            (runsI_seq _ _ _ 0 5 12 x y1 y2 q1 q2) q3) q4) q5) q6) q7) q8) q9') q10'
  try rw [lenR] at all
  try rw [lenR] at all
  try rw [lenR] at all
  try rw [lenR] at all
  try rw [Found.Pnp2903.len_rep] at all
  try rw [hK] at all
  refine ⟨_, y10, fpb _ _ _ _ _ _ _ _ hn9 hn10, all, (kO 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((jO 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((o8 14 rfl rfl).trans ((o7 14 rfl rfl rfl).trans ((o6 14 rfl rfl).trans ((o5 14 rfl rfl rfl).trans ((o4 14 rfl rfl).trans ((o3 14 rfl rfl).trans ((o2 14 rfl rfl rfl).trans (a14))))))))), ?_, ?_⟩
  · rw [k16, jv, val_pad]
  · intro i i14 i16
    cases e21 : Nat.beq i 21 with
    | true => rw [Nat.eq_of_beq_eq_true e21]; exact (kO 21 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j21.trans h21.symm)
    | false =>
      cases e22 : Nat.beq i 22 with
      | true => rw [Nat.eq_of_beq_eq_true e22]; exact (kO 22 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j22.trans h22.symm)
      | false =>
        cases e23 : Nat.beq i 23 with
        | true => rw [Nat.eq_of_beq_eq_true e23]; exact (kO 23 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j23.trans h23.symm)
        | false =>
          cases e24 : Nat.beq i 24 with
          | true => rw [Nat.eq_of_beq_eq_true e24]; exact (kO 24 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j24.trans h24.symm)
          | false =>
            cases e25 : Nat.beq i 25 with
            | true => rw [Nat.eq_of_beq_eq_true e25]; exact (kO 25 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j25.trans h25.symm)
            | false =>
              cases e26 : Nat.beq i 26 with
              | true => rw [Nat.eq_of_beq_eq_true e26]; exact (kO 26 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j26.trans h26.symm)
              | false =>
                cases e27 : Nat.beq i 27 with
                | true => rw [Nat.eq_of_beq_eq_true e27]; exact (kO 27 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j27.trans h27.symm)
                | false =>
                  cases e29 : Nat.beq i 29 with
                  | true => rw [Nat.eq_of_beq_eq_true e29]; exact (kO 29 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j29.trans h29.symm)
                  | false =>
                    cases e30 : Nat.beq i 30 with
                    | true => rw [Nat.eq_of_beq_eq_true e30]; exact k30.trans h30.symm
                    | false =>
                      cases e31 : Nat.beq i 31 with
                      | true => rw [Nat.eq_of_beq_eq_true e31]; exact (kO 31 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j31.trans h31.symm)
                      | false =>
                        cases e32 : Nat.beq i 32 with
                        | true => rw [Nat.eq_of_beq_eq_true e32]; exact (kO 32 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j32.trans h32.symm)
                        | false =>
                          cases e33 : Nat.beq i 33 with
                          | true => rw [Nat.eq_of_beq_eq_true e33]; exact (kO 33 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j33.trans h33.symm)
                          | false =>
                            cases e34 : Nat.beq i 34 with
                            | true => rw [Nat.eq_of_beq_eq_true e34]; exact (kO 34 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j34.trans h34.symm)
                            | false =>
                              cases e35 : Nat.beq i 35 with
                              | true => rw [Nat.eq_of_beq_eq_true e35]; exact (kO 35 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j35.trans h35.symm)
                              | false =>
                                cases e36 : Nat.beq i 36 with
                                | true => rw [Nat.eq_of_beq_eq_true e36]; exact k36.trans h36.symm
                                | false =>
                                  cases e37 : Nat.beq i 37 with
                                  | true => rw [Nat.eq_of_beq_eq_true e37]; exact k37.trans h37.symm
                                  | false =>
                                    cases e38 : Nat.beq i 38 with
                                    | true => rw [Nat.eq_of_beq_eq_true e38]; exact (kO 38 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j38.trans h38.symm)
                                    | false =>
                                      cases e39 : Nat.beq i 39 with
                                      | true => rw [Nat.eq_of_beq_eq_true e39]; exact k39.trans h39.symm
                                      | false =>
                                        cases e40 : Nat.beq i 40 with
                                        | true => rw [Nat.eq_of_beq_eq_true e40]; exact (kO 40 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j40.trans h40.symm)
                                        | false =>
                                          cases e41 : Nat.beq i 41 with
                                          | true => rw [Nat.eq_of_beq_eq_true e41]; exact k41.trans h41.symm
                                          | false =>
                                            cases e42 : Nat.beq i 42 with
                                            | true => rw [Nat.eq_of_beq_eq_true e42]; exact (kO 42 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j42.trans h42.symm)
                                            | false =>
                                              cases e43 : Nat.beq i 43 with
                                              | true => rw [Nat.eq_of_beq_eq_true e43]; exact (kO 43 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j43.trans h43.symm)
                                              | false =>
                                                cases e44 : Nat.beq i 44 with
                                                | true => rw [Nat.eq_of_beq_eq_true e44]; exact (kO 44 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j44.trans h44.symm)
                                                | false =>
                                                  cases e45 : Nat.beq i 45 with
                                                  | true => rw [Nat.eq_of_beq_eq_true e45]; exact (kO 45 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j45.trans h45.symm)
                                                  | false =>
                                                    cases e46 : Nat.beq i 46 with
                                                    | true => rw [Nat.eq_of_beq_eq_true e46]; exact (kO 46 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (j46.trans h46.symm)
                                                    | false =>
                                                      cases e50 : Nat.beq i 50 with
                                                      | true => rw [Nat.eq_of_beq_eq_true e50]; exact (kO 50 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((jO 50 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((o8 50 rfl rfl).trans ((o7 50 rfl rfl rfl).trans (f50.trans h50.symm))))
                                                      | false =>
                                                        cases e51 : Nat.beq i 51 with
                                                        | true => rw [Nat.eq_of_beq_eq_true e51]; exact (kO 51 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((jO 51 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (h51'.trans h51.symm))
                                                        | false =>
                                                          cases e52 : Nat.beq i 52 with
                                                          | true => rw [Nat.eq_of_beq_eq_true e52]; exact (kO 52 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((jO 52 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((o8 52 rfl rfl).trans ((o7 52 rfl rfl rfl).trans (f52.trans h52.symm))))
                                                          | false =>
                                                            cases e53 : Nat.beq i 53 with
                                                            | true => rw [Nat.eq_of_beq_eq_true e53]; exact k53.trans h53.symm
                                                            | false =>
                                                              cases e55 : Nat.beq i 55 with
                                                              | true => rw [Nat.eq_of_beq_eq_true e55]; exact k55.trans ((jO 55 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((o8 55 rfl rfl).trans ((o7 55 rfl rfl rfl).trans ((o6 55 rfl rfl).trans ((o5 55 rfl rfl rfl).trans ((o4 55 rfl rfl).trans ((o3 55 rfl rfl).trans ((o2 55 rfl rfl rfl).trans ((o1 55 rfl rfl).trans (rfl))))))))))
                                                              | false =>
                                                                cases e56 : Nat.beq i 56 with
                                                                | true => rw [Nat.eq_of_beq_eq_true e56]; exact k56.trans h56.symm
                                                                | false =>
                                                                  cases e57 : Nat.beq i 57 with
                                                                  | true => rw [Nat.eq_of_beq_eq_true e57]; exact (kO 57 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((jO 57 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((o8 57 rfl rfl).trans ((o7 57 rfl rfl rfl).trans ((o6 57 rfl rfl).trans ((o5 57 rfl rfl rfl).trans ((o4 57 rfl rfl).trans (c57.trans h57.symm)))))))
                                                                  | false =>
                                                                    cases e58 : Nat.beq i 58 with
                                                                    | true => rw [Nat.eq_of_beq_eq_true e58]; exact (kO 58 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((jO 58 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((o8 58 rfl rfl).trans ((o7 58 rfl rfl rfl).trans ((o6 58 rfl rfl).trans ((o5 58 rfl rfl rfl).trans (d58.trans h58.symm))))))
                                                                    | false =>
                                                                      cases e59 : Nat.beq i 59 with
                                                                      | true => rw [Nat.eq_of_beq_eq_true e59]; exact (kO 59 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((jO 59 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((o8 59 rfl rfl).trans ((o7 59 rfl rfl rfl).trans ((o6 59 rfl rfl).trans ((o5 59 rfl rfl rfl).trans ((o4 59 rfl rfl).trans (c59.trans h59.symm)))))))
                                                                      | false =>
                                                                        cases e60 : Nat.beq i 60 with
                                                                        | true => rw [Nat.eq_of_beq_eq_true e60]; exact (kO 60 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans ((jO 60 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (h60'.trans h60.symm))
                                                                        | false =>
                                                                          rw [kO i i16 e30 e36 e37 e39 e41 e53 e55 e56, jO i e21 e22 e23 e24 e25 e26 e27 e29 e30 e31 e32 e33 e34 e35 e36 e38 e39 e40 e41 e42 e43 e44 e45 e46, o8 i e60 e51, o7 i e51 e46 e60, o6 i e52 e50, o5 i e50 e31 e52, o4 i e58 e30, o3 i e59 e57, o2 i e57 e30 e59, o1 i i14 e58]

end Found.Pnp2930

#print axioms Found.Pnp2930.len_app'
#print axioms Found.Pnp2930.val_pad
#print axioms Found.Pnp2930.fLPf
#print axioms Found.Pnp2930.fFINf
#print axioms Found.Pnp2930.fpb
#print axioms Found.Pnp2930.fp_run
