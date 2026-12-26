/-
  T330 piece 2929. found/Pnp2929 -- cell 3, step C2e-6: the final comparison and the flip.
  FIN (62 instructions) takes z from 30 (width W + 1, val z < 2 ^ W), copies the turned-over word notL T from its
  master register 55 (restoring 55), adds z + notL T + 1 and reads the top bit c = not [T <= z] (Pnp2924 cmp_msb). It
  then writes onto 16 the bit xb [T <= z] fl, fl read from the flag register 53 (restored). With T = floor(K / 2) + 1 and
  K = S + 2 offs, [T <= z] is majZ (Pnp2923 maj_z), so FIN writes the bit of satF.
    * FIN, fA, flag_out, fin_run.
  CIC dependence: none.
-/
import found.Pnp2928
import lib.acc.AccLayerC
import lib.Semi
namespace Found.Pnp2929
set_option autoImplicit false
open Found.Pnp20 (Ins upd nthI revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_push)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (fragAt_head fragAt_skip runsI_fragI)
open Found.Pnp2872 (addBits addP)
open Found.Pnp2873 (val)
open Found.Pnp2881 (add_run)
open Found.Pnp2907 (clr_run)
open Found.Pnp2917 (notL len_notL)
open Found.Pnp2918 (mv1_run mv2_run)
open Found.Pnp2919 (revApp_snoc)
open Found.Pnp2920 (rr0 lenR)
open Found.Pnp2924 (cmp_msb)
def finPre : List Ins :=
  [.pop 30 5 1 3, .push 37 false, .jmp 0, .push 37 true, .jmp 0,
   .pop 37 10 6 8, .push 36 false, .jmp 5, .push 36 true, .jmp 5,
   .pop 55 17 11 14, .push 39 false, .push 56 false, .jmp 10, .push 39 true, .push 56 true, .jmp 10,
   .pop 56 22 18 20, .push 55 false, .jmp 17, .push 55 true, .jmp 17,
   .jmp 34]

def finPost : List Ins :=
  [.pop 41 46 46 54, .pop 41 47 46 46,
   .pop 53 48 48 51, .push 53 false, .push 16 true, .jmp 62, .push 53 true, .push 16 false, .jmp 62,
   .pop 41 55 54 54,
   .pop 53 56 56 59, .push 53 false, .push 16 false, .jmp 62, .push 53 true, .push 16 true, .jmp 62]

/-- **the final comparison and flip; exit 62.** -/
def FIN : List Ins := finPre ++ (shiftL 23 (addP 36 39 41) ++ finPost)

theorem fA : Found.Pnp21.Frag FIN 23 (addP 36 39 41) := by
  have f := fragAt_skip finPre _ 0 23 (addP 36 39 41) (fragAt_head 23 (addP 36 39 41) finPost)
  exact f

/-- **reading the flag and writing the bit.** -/
theorem flag_out (P : List Ins) (a e : Nat) (bF bT : Bool)
    (h0 : nthI P a = some (.pop 53 (a + 1) (a + 1) (a + 4))) (h1 : nthI P (a + 1) = some (.push 53 false))
    (h2 : nthI P (a + 2) = some (.push 16 bF)) (h3 : nthI P (a + 3) = some (.jmp e))
    (h4 : nthI P (a + 4) = some (.push 53 true)) (h5 : nthI P (a + 5) = some (.push 16 bT))
    (h6 : nthI P (a + 6) = some (.jmp e)) (fl : Bool) (x : Nat -> List Bool) (h53 : x 53 = [fl]) (h16 : x 16 = []) :
    Exists fun y : Nat -> List Bool => RunsI P 4 a x e y /\ y 53 = [fl] /\ y 16 = [cond fl bT bF] /\
      (forall i, Nat.beq i 16 = false -> Nat.beq i 53 = false -> y i = x i) := by
  cases fl with
  | false =>
    have s1 := run1I_pop0 P a 53 (a + 1) (a + 1) (a + 4) h0 x [] h53
    have s2 := run1I_push P (a + 1) 53 false h1 (upd x 53 [])
    have s3 := run1I_push P (a + 2) 16 bF h2 (upd (upd x 53 []) 53 (false :: upd x 53 [] 53))
    have s4 := run1I_jmp P (a + 3) e h3 (upd (upd (upd x 53 []) 53 (false :: upd x 53 [] 53)) 16 (bF :: (upd (upd x 53 []) 53 (false :: upd x 53 [] 53)) 16))
    refine ⟨_, runsI_seq _ 3 1 a (a + 3) e x _ _ (runsI_seq _ 2 1 a (a + 2) (a + 3) x _ _
      (runsI_seq _ 1 1 a (a + 1) (a + 2) x _ _ s1 s2) s3) s4, ?_, ?_, ?_⟩
    · rw [upd_other _ 16 53 _ rfl, upd_same, upd_same]
    · rw [upd_same, upd_other _ 53 16 _ rfl, upd_other x 53 16 _ rfl, h16]; rfl
    · intro i i16 i53
      rw [upd_other _ 16 i _ i16, upd_other _ 53 i _ i53, upd_other x 53 i _ i53]
  | true =>
    have s1 := run1I_pop1 P a 53 (a + 1) (a + 1) (a + 4) h0 x [] h53
    have s2 := run1I_push P (a + 4) 53 true h4 (upd x 53 [])
    have s3 := run1I_push P (a + 5) 16 bT h5 (upd (upd x 53 []) 53 (true :: upd x 53 [] 53))
    have s4 := run1I_jmp P (a + 6) e h6 (upd (upd (upd x 53 []) 53 (true :: upd x 53 [] 53)) 16 (bT :: (upd (upd x 53 []) 53 (true :: upd x 53 [] 53)) 16))
    refine ⟨_, runsI_seq _ 3 1 a (a + 6) e x _ _ (runsI_seq _ 2 1 a (a + 5) (a + 6) x _ _
      (runsI_seq _ 1 1 a (a + 4) (a + 5) x _ _ s1 s2) s3) s4, ?_, ?_, ?_⟩
    · rw [upd_other _ 16 53 _ rfl, upd_same, upd_same]
    · rw [upd_same, upd_other _ 53 16 _ rfl, upd_other x 53 16 _ rfl, h16]; rfl
    · intro i i16 i53
      rw [upd_other _ 16 i _ i16, upd_other _ 53 i _ i53, upd_other x 53 i _ i53]

/-- **The final comparison: 16 receives xb [T <= z] fl.** -/
theorem fin_run (W : Nat) (z T : List Bool) (fl : Bool) (hz : z.length = W + 1) (hzlt : val z < 2 ^ W)
    (hT : T.length = W + 1) (hTlt : val T < 2 ^ W) (x : Nat -> List Bool) (h30 : x 30 = z)
    (h55 : x 55 = revApp (notL T) []) (h53 : x 53 = [fl]) (h16 : x 16 = []) (h36 : x 36 = []) (h37 : x 37 = [])
    (h39 : x 39 = []) (h41 : x 41 = []) (h56 : x 56 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool =>
      n <= 18 * (W + 1) + 11 /\ RunsI FIN n 0 x 62 y /\ y 16 = [LibAccLayerC.xb (Nat.ble (val T) (val z)) fl] /\
      y 53 = [fl] /\ y 55 = x 55 /\ y 30 = [] /\ y 36 = [] /\ y 37 = [] /\ y 39 = [] /\ y 41 = [] /\ y 56 = [] /\
      (forall i, Nat.beq i 16 = false -> Nat.beq i 30 = false -> Nat.beq i 36 = false -> Nat.beq i 37 = false ->
        Nat.beq i 39 = false -> Nat.beq i 41 = false -> Nat.beq i 53 = false -> Nat.beq i 55 = false ->
        Nat.beq i 56 = false -> y i = x i) := by
  have ⟨y1, q1, a30, a37, aO⟩ := mv1_run FIN 0 30 37 rfl rfl rfl rfl rfl rfl z x h30
  rw [h37] at a37
  have ⟨y2, q2, b37, b36, bO⟩ := mv1_run FIN 5 37 36 rfl rfl rfl rfl rfl rfl _ y1 a37
  rw [aO 36 rfl rfl, h36, rr0] at b36
  have ⟨y3, q3, c55, c39, c56, cO⟩ := mv2_run FIN 10 55 39 56 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ y2
    ((bO 55 rfl rfl).trans ((aO 55 rfl rfl).trans h55))
  rw [bO 39 rfl rfl, aO 39 rfl rfl, h39, rr0] at c39
  rw [bO 56 rfl rfl, aO 56 rfl rfl, h56, rr0] at c56
  have ⟨y4, q4, d56, d55, dO⟩ := mv1_run FIN 17 56 55 rfl rfl rfl rfl rfl rfl _ y3 c56
  rw [c55] at d55
  have q5 := run1I_jmp FIN 22 34 rfl y4
  have hl : z.length = (notL T).length := hz.trans ((len_notL T).trans hT).symm
  have e41 : y4 41 = [] := (dO 41 rfl rfl).trans ((cO 41 rfl rfl rfl).trans ((bO 41 rfl rfl).trans
    ((aO 41 rfl rfl).trans h41)))
  have ⟨y5, q6, f41, f36, f39, fO⟩ := add_run 36 39 41 rfl rfl rfl z (notL T) true [] y4 hl
    ((dO 36 rfl rfl).trans ((cO 36 rfl rfl rfl).trans b36)) ((dO 39 rfl rfl).trans c39) e41
  have q6' := runsI_fragI FIN 23 (addP 36 39 41) fA _ 11 22 y4 y5 q6
  have ⟨L0, c, ec, h0, hc⟩ := cmp_msb W z T hz hT hzlt hTlt
  rw [ec, revApp_snoc] at f41
  have e53 : y5 53 = [fl] := (fO 53 rfl rfl rfl).trans ((dO 53 rfl rfl).trans ((cO 53 rfl rfl rfl).trans
    ((bO 53 rfl rfl).trans ((aO 53 rfl rfl).trans h53))))
  have e16 : y5 16 = [] := (fO 16 rfl rfl rfl).trans ((dO 16 rfl rfl).trans ((cO 16 rfl rfl rfl).trans
    ((bO 16 rfl rfl).trans ((aO 16 rfl rfl).trans h16))))
  have pre := runsI_seq _ _ _ 0 34 45 x y4 y5 (runsI_seq _ _ 1 0 22 34 x y4 y4
    (runsI_seq _ _ _ 0 17 22 x y3 y4 (runsI_seq _ _ _ 0 10 17 x y2 y3
      (runsI_seq _ _ _ 0 5 10 x y1 y2 q1 q2) q3) q4) q5) q6'
  rw [len_notL, hz, hT] at pre
  have o41 : forall i, Nat.beq i 41 = false -> upd y5 41 (revApp L0 []) i = y5 i :=
    fun i hi => upd_other y5 41 i _ hi
  -- the common facts of y5, then the two branches
  have k55 : y5 55 = x 55 := (fO 55 rfl rfl rfl).trans (d55.trans h55.symm)
  have k30 : y5 30 = [] := (fO 30 rfl rfl rfl).trans ((dO 30 rfl rfl).trans ((cO 30 rfl rfl rfl).trans
    ((bO 30 rfl rfl).trans a30)))
  have k37 : y5 37 = [] := (fO 37 rfl rfl rfl).trans ((dO 37 rfl rfl).trans ((cO 37 rfl rfl rfl).trans b37))
  have k56 : y5 56 = [] := (fO 56 rfl rfl rfl).trans d56
  have kO : forall i, Nat.beq i 30 = false -> Nat.beq i 36 = false -> Nat.beq i 37 = false ->
      Nat.beq i 39 = false -> Nat.beq i 41 = false -> Nat.beq i 55 = false -> Nat.beq i 56 = false -> y5 i = x i :=
    fun i i30 i36 i37 i39 i41 i55 i56 => by
      rw [fO i i36 i39 i41, dO i i56 i55, cO i i55 i39 i56, bO i i37 i36, aO i i30 i37]
  cases c with
  | false =>
    have hb : Nat.ble (val T) (val z) = true := by
      cases h : Nat.ble (val T) (val z) with
      | true => rfl
      | false => rw [h] at hc; cases hc
    have s7 := run1I_pop0 FIN 45 41 46 46 54 rfl y5 _ f41
    have ⟨y7, q8, g41, gO⟩ := clr_run FIN 46 41 rfl _ (upd y5 41 (revApp L0 [])) (upd_same y5 41 _)
    have ⟨y8, q9, h53', h16', hO⟩ := flag_out FIN 47 62 true false rfl rfl rfl rfl rfl rfl rfl fl y7
      ((gO 53 rfl).trans ((o41 53 rfl).trans e53)) ((gO 16 rfl).trans ((o41 16 rfl).trans e16))
    have all := runsI_seq _ _ 4 0 47 62 x y7 y8 (runsI_seq _ _ _ 0 46 47 x _ y7
      (runsI_seq _ _ 1 0 45 46 x y5 _ pre s7) q8) q9
    try rw [(lenR z).trans hz] at all
    try rw [(lenR (notL T)).trans ((len_notL T).trans hT)] at all
    try rw [(lenR L0).trans h0] at all
    try rw [hz] at all
    try rw [(len_notL T).trans hT] at all
    refine ⟨_, y8, Nat.le_of_eq ?_, all, ?_, h53', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · lib_nat
    · rw [h16', hb]; cases fl <;> rfl
    · rw [hO 55 rfl rfl, gO 55 rfl, o41 55 rfl]; exact k55
    · rw [hO 30 rfl rfl, gO 30 rfl, o41 30 rfl]; exact k30
    · rw [hO 36 rfl rfl, gO 36 rfl, o41 36 rfl]; exact f36
    · rw [hO 37 rfl rfl, gO 37 rfl, o41 37 rfl]; exact k37
    · rw [hO 39 rfl rfl, gO 39 rfl, o41 39 rfl]; exact f39
    · rw [hO 41 rfl rfl]; exact g41
    · rw [hO 56 rfl rfl, gO 56 rfl, o41 56 rfl]; exact k56
    · intro i i16 i30 i36 i37 i39 i41 i53 i55 i56
      rw [hO i i16 i53, gO i i41, o41 i i41]; exact kO i i30 i36 i37 i39 i41 i55 i56
  | true =>
    have hb : Nat.ble (val T) (val z) = false := by
      cases h : Nat.ble (val T) (val z) with
      | false => rfl
      | true => rw [h] at hc; cases hc
    have s7 := run1I_pop1 FIN 45 41 46 46 54 rfl y5 _ f41
    have ⟨y7, q8, g41, gO⟩ := clr_run FIN 54 41 rfl _ (upd y5 41 (revApp L0 [])) (upd_same y5 41 _)
    have ⟨y8, q9, h53', h16', hO⟩ := flag_out FIN 55 62 false true rfl rfl rfl rfl rfl rfl rfl fl y7
      ((gO 53 rfl).trans ((o41 53 rfl).trans e53)) ((gO 16 rfl).trans ((o41 16 rfl).trans e16))
    have all := runsI_seq _ _ 4 0 55 62 x y7 y8 (runsI_seq _ _ _ 0 54 55 x _ y7
      (runsI_seq _ _ 1 0 45 54 x y5 _ pre s7) q8) q9
    try rw [(lenR z).trans hz] at all
    try rw [(lenR (notL T)).trans ((len_notL T).trans hT)] at all
    try rw [(lenR L0).trans h0] at all
    try rw [hz] at all
    try rw [(len_notL T).trans hT] at all
    refine ⟨_, y8, Nat.le_of_eq ?_, all, ?_, h53', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · lib_nat
    · rw [h16', hb]; cases fl <;> rfl
    · rw [hO 55 rfl rfl, gO 55 rfl, o41 55 rfl]; exact k55
    · rw [hO 30 rfl rfl, gO 30 rfl, o41 30 rfl]; exact k30
    · rw [hO 36 rfl rfl, gO 36 rfl, o41 36 rfl]; exact f36
    · rw [hO 37 rfl rfl, gO 37 rfl, o41 37 rfl]; exact k37
    · rw [hO 39 rfl rfl, gO 39 rfl, o41 39 rfl]; exact f39
    · rw [hO 41 rfl rfl]; exact g41
    · rw [hO 56 rfl rfl, gO 56 rfl, o41 56 rfl]; exact k56
    · intro i i16 i30 i36 i37 i39 i41 i53 i55 i56
      rw [hO i i16 i53, gO i i41, o41 i i41]; exact kO i i30 i36 i37 i39 i41 i55 i56

end Found.Pnp2929

#print axioms Found.Pnp2929.fA
#print axioms Found.Pnp2929.flag_out
#print axioms Found.Pnp2929.fin_run
