/-
  T330 piece 2415. found/Pnp2415 -- one round of the end-case scan (cell 3, step (S0')).

  Inv z0 B WR y: 90 holds the reversed word WR, 91 = dbl z0 ++ 11, 92 = 1^B, 62 and 93-96 are empty and every
  register from 100 on is empty. it_run: one round from 125 in scP k (Pnp2414). If |WR| > B it reaches the exit 295
  within ltB steps. Otherwise it calls U on enc z0 W with W = rev WR: if U accepts it reaches 293 (found), and if
  not it clears 100-179, increments WR and is back at 125 with Inv z0 B (incR WR), within itB steps. Every exit
  keeps the registers below 90 other than 62 (Fr). lt_runF is lt_run (Pnp2414) with the frame on both branches;
  cont_run is the clearing and increment part; memN_lo is the frame tool for registers below 90.
    * lo90, beq_lt', memN_lo, bg, ch, ch2, lt_runF, Inv, Fr, at201, at202, at292, cont_run, ltB, popA, mbB, itB,
      it_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2414
import lib.Semi

namespace Found.Pnp2415

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len)
open Found.Pnp4 (enc dbl)
open Found.Pnp67 (relocP)
open Found.Pnp77 (clr clrAll clrAll_run)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2360 (dupP dup_run app_nil2)
open Found.Pnp2377 (mv_step)
open Found.Pnp2400 (uP uR)
open Found.Pnp2410 (incP incR inc_run)
open Found.Pnp2412 (scHead memN_hi)
open Found.Pnp2413 (uBd cu_run le_split)
open Found.Pnp2414 (ltP P2 ENDs scA scP f_call at_ret2)

def lo90 : List Nat -> Bool
  | [] => true
  | a :: L => (Nat.beq a 62 || Nat.ble 90 a) && lo90 L

theorem beq_lt' (j a : Nat) (h : j < a) : Nat.beq j a = false := by
  cases e : Nat.beq j a with
  | false => rfl
  | true =>
    have e2 := Found.Pnp2406.beq_true j a e
    rw [e2] at h
    exact absurd h (Nat.lt_irrefl a)

theorem memN_lo (j : Nat) (hj : j < 90) (h62 : Nat.beq j 62 = false) : forall L : List Nat, lo90 L = true ->
    memN j L = false
  | [], _ => rfl
  | a :: L, h => by
    show (Nat.beq j a || memN j L) = false
    have ha := Found.Pnp2367.and_l _ _ h
    have hr := memN_lo j hj h62 L (Found.Pnp2367.and_r _ _ h)
    cases e : Nat.beq a 62 with
    | true =>
      rw [Found.Pnp2406.beq_true a 62 e, h62, hr]
      rfl
    | false =>
      rw [e] at ha
      have hb : 90 <= a := Found.Pnp2367.ble_le 90 a ha
      rw [beq_lt' j a (Nat.lt_of_lt_of_le hj hb), hr]
      rfl

theorem bg (i a : Nat) (ha : a + 1 <= 100) (hi : 100 <= i) : Nat.beq i a = false :=
  Found.Pnp2406.beq_gt i a (Nat.lt_of_lt_of_le ha hi)

theorem ch (M N A c : Nat) (h : M <= N + A) : M + c <= N + (A + c) := by
  have e : N + A + c = N + (A + c) := by lib_nat
  rw [← e]
  exact Nat.add_le_add_right h c

theorem ch2 (M M' N A c : Nat) (h : M <= N + A) (h' : M' <= M + c) : M' <= N + (A + c) :=
  Nat.le_trans h' (ch M N A c h)

theorem lt_runF (prog : List Ins) (o xB : Nat) (hf : Frag prog o (ltP xB)) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (l : List Bool) (t N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y -> y 96 = l -> y 62 = tr t ->
    match Nat.ble l.length t with
    | true => Exists fun M => Exists fun z => M <= N + (2 * l.length + t + 2) /\ Runs prog M o0 x0 (o + 3) z /\
        z 96 = [] /\ z 62 = [] /\ (forall j, Nat.beq j 96 = false -> Nat.beq j 62 = false -> z j = y j)
    | false => Exists fun M => Exists fun z => M <= N + (2 * t + 2) /\ Runs prog M o0 x0 (o + xB) z /\
        (forall j, Nat.beq j 96 = false -> Nat.beq j 62 = false -> z j = y j)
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
      show Exists fun M => Exists fun z => M <= N + (2 * 0 + 2) /\ Runs prog M o0 x0 (o + xB) z /\
        (forall j, Nat.beq j 96 = false -> Nat.beq j 62 = false -> z j = y j)
      exact Exists.intro _ (Exists.intro _ (And.intro (Nat.le_refl _) (And.intro r2
        (fun j a _ => by rw [upd_other _ 96 j _ a]))))
    | succ t' =>
      have r2 := Found.Pnp2345.pop_after prog _ o0 x0 (o + 1) _ r1 62 (o + xB) o o (hf 1 _ rfl) true (tr t') z62
      have e2 : Found.Pnp70.bsel true o o = o + 0 := rfl
      rw [e2] at r2
      have ih := lt_runF prog o xB hf o0 x0 l t' _ _ r2 (by rw [upd_other _ 62 96 _ rfl, upd_same])
        (upd_same _ _ _)
      show match Nat.ble l.length t' with
        | true => Exists fun M => Exists fun z => M <= N + (2 * (l.length + 1) + (t' + 1) + 2) /\
            Runs prog M o0 x0 (o + 3) z /\ z 96 = [] /\ z 62 = [] /\
            (forall j, Nat.beq j 96 = false -> Nat.beq j 62 = false -> z j = y j)
        | false => Exists fun M => Exists fun z => M <= N + (2 * (t' + 1) + 2) /\ Runs prog M o0 x0 (o + xB) z /\
            (forall j, Nat.beq j 96 = false -> Nat.beq j 62 = false -> z j = y j)
      cases hb : Nat.ble l.length t' with
      | false =>
        rw [hb] at ih
        obtain ⟨M, z, bz, rz, fz⟩ := ih
        refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz ?_)))
        · have e : N + (2 * (t' + 1) + 2) = N + 1 + 1 + (2 * t' + 2) := by lib_nat
          rw [e]
          exact bz
        · intro j a c
          rw [fz j a c, upd_other _ 62 j _ c, upd_other _ 96 j _ a]
      | true =>
        rw [hb] at ih
        obtain ⟨M, z, bz, rz, z96, z62', fz⟩ := ih
        refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro z96 (And.intro z62' ?_)))))
        · have e : N + (2 * (l.length + 1) + (t' + 1) + 2) = N + 1 + 1 + (2 * l.length + t' + 2) + 1 := by lib_nat
          rw [e]
          exact Nat.le_succ_of_le bz
        · intro j a c
          rw [fz j a c, upd_other _ 62 j _ c, upd_other _ 96 j _ a]

def Inv (z0 : List Bool) (B : Nat) (WR : List Bool) (y : Nat -> List Bool) : Prop :=
  y 90 = WR /\ y 91 = dbl z0 ++ tr 2 /\ y 92 = tr B /\ y 62 = [] /\ y 93 = [] /\ y 94 = [] /\ y 95 = [] /\
    y 96 = [] /\ (forall i, 100 <= i -> y i = [])

def Fr (y q : Nat -> List Bool) : Prop := forall j, j < 90 -> Nat.beq j 62 = false -> q j = y j

set_option maxRecDepth 20000 in
theorem at201 (k : Nat) : nthI (scP k) 201 = some (Ins.jmp (P2 k)) := rfl

set_option maxRecDepth 20000 in
theorem at202 (k : Nat) : nthI (scP k) 202 = some (Ins.pop 116 203 203 293) := rfl

set_option maxRecDepth 20000 in
theorem at292 (k : Nat) : nthI (scP k) 292 = some (Ins.jmp 125) := rfl

set_option maxRecDepth 20000 in
theorem cont_run (k : Nat) (z0 : List Bool) (B : Nat) (WR : List Bool) (Mb N : Nat) (x0 q : Nat -> List Bool)
    (h : Runs (scP k) N 0 x0 203 q) (q90 : q 90 = WR) (q91 : q 91 = dbl z0 ++ tr 2) (q92 : q 92 = tr B)
    (q62 : q 62 = []) (q93 : q 93 = []) (q94 : q 94 = []) (q95 : q 95 = []) (q96 : q 96 = [])
    (hlen : forall j, j < 80 -> (q (100 + j)).length <= Mb) (hhi : forall j, 80 <= j -> q (j + 100) = []) :
    Exists fun M => Exists fun r => M <= N + (80 * (Mb + 1) + (6 * WR.length + 6) + 1) /\
      Runs (scP k) M 0 x0 125 r /\ Inv z0 B (incR WR) r /\
      (forall j, j < 100 -> Nat.beq j 90 = false -> Nat.beq j 93 = false -> r j = q j) := by
  have hA : Frag (scP k) 0 (scA k) := frag_pre (scP k) 0 (scA k) _ (Found.Pnp59.frag_self (scP k))
  have f203 : Frag (scP k) 203 (clrAll 100 80) := frag_mid (scP k) 0 (scHead 251 ++ ([Ins.jmp 299] ++ ((mvallP 62 92).map (shift 120) ++ ((dupP 92 62 94 95).map (shift 125) ++ ((dupP 90 96 94 95).map (shift 142) ++ ((ltP 136).map (shift 159) ++ ((dupP 90 96 94 95).map (shift 162) ++ ((mvallP 96 113).map (shift 179) ++ ((dupP 91 113 94 95).map (shift 184) ++ ([Ins.jmp (P2 k), Ins.pop 116 203 203 293])))))))))) (clrAll 100 80) _ hA
  have f283 : Frag (scP k) 283 (incP) := frag_mid (scP k) 0 (scHead 251 ++ ([Ins.jmp 299] ++ ((mvallP 62 92).map (shift 120) ++ ((dupP 92 62 94 95).map (shift 125) ++ ((dupP 90 96 94 95).map (shift 142) ++ ((ltP 136).map (shift 159) ++ ((dupP 90 96 94 95).map (shift 162) ++ ((mvallP 96 113).map (shift 179) ++ ((dupP 91 113 94 95).map (shift 184) ++ ([Ins.jmp (P2 k), Ins.pop 116 203 203 293] ++ ((clrAll 100 80).map (shift 203)))))))))))) (incP) _ hA
  obtain ⟨N1, y1, b1, r1, c1, g1⟩ := clrAll_run (scP k) Mb 80 100 203 q f203 hlen
  have R1 := runs_seq _ _ _ _ _ _ _ _ _ h r1
  have k90 : y1 90 = WR := by rw [g1 90 (Or.inl (Found.Pnp2367.ble_le 91 100 rfl)), q90]
  have k93 : y1 93 = [] := by rw [g1 93 (Or.inl (Found.Pnp2367.ble_le 94 100 rfl)), q93]
  obtain ⟨M2, y2, b2, r2, i90, i93, g2⟩ := inc_run (scP k) 283 f283 0 x0 WR _ y1 R1 k90 k93
  have R3 := Found.Pnp2345.jmp_after (scP k) M2 0 x0 292 y2 r2 125 (at292 k)
  refine Exists.intro (M2 + 1) (Exists.intro y2 (And.intro ?_ (And.intro R3 (And.intro ?_ ?_))))
  · have a := Nat.le_trans b2 (Nat.add_le_add_right (Nat.add_le_add_left b1 N) _)
    have e : N + (80 * (Mb + 1) + (6 * WR.length + 6) + 1) = N + 80 * (Mb + 1) + (6 * WR.length + 6) + 1 := by
      lib_nat
    rw [e]
    exact Nat.add_le_add_right a 1
  · have lo : forall r, r + 1 <= 100 -> Nat.beq r 90 = false -> Nat.beq r 93 = false -> y2 r = q r := by
      intro r hr a c
      rw [g2 r a c, g1 r (Or.inl hr)]
    refine And.intro i90 (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro i93 (And.intro ?_ (And.intro ?_
      (And.intro ?_ ?_)))))))
    · rw [lo 91 (Found.Pnp2367.ble_le 92 100 rfl) rfl rfl, q91]
    · rw [lo 92 (Found.Pnp2367.ble_le 93 100 rfl) rfl rfl, q92]
    · rw [lo 62 (Found.Pnp2367.ble_le 63 100 rfl) rfl rfl, q62]
    · rw [lo 94 (Found.Pnp2367.ble_le 95 100 rfl) rfl rfl, q94]
    · rw [lo 95 (Found.Pnp2367.ble_le 96 100 rfl) rfl rfl, q95]
    · rw [lo 96 (Found.Pnp2367.ble_le 97 100 rfl) rfl rfl, q96]
    · intro i hi
      rw [g2 i (bg i 90 (Found.Pnp2367.ble_le 91 100 rfl) hi) (bg i 93 (Found.Pnp2367.ble_le 94 100 rfl) hi)]
      obtain ⟨c, hc⟩ := le_split 100 i hi
      rw [hc]
      cases Nat.lt_or_ge c 80 with
      | inl hl =>
        have e : c + 100 = 100 + c := Nat.add_comm c 100
        rw [e]
        exact c1 c hl
      | inr hg =>
        have hb : 100 + 80 <= c + 100 := by
          rw [Nat.add_comm c 100]
          exact Nat.add_le_add_left hg 100
        rw [g1 (c + 100) (Or.inr hb)]
        exact hhi c hg
  · intro j hj a c
    rw [g2 j a c, g1 j (Or.inl hj)]

def ltB (B L : Nat) : Nat := 0 + (10 * B + 3) + (10 * L + 3) + (2 * B + 2)

def popA (k : Nat) (z0 : List Bool) (B : Nat) (WR : List Bool) : Nat :=
  0 + (10 * B + 3) + (10 * WR.length + 3) + (2 * WR.length + B + 2) + (10 * WR.length + 3) + (3 * WR.length + 1) +
    (10 * (dbl z0 ++ tr 2).length + 3) + 1 + uBd k z0 (revApp WR []) + 1 + 1

def mbB (k : Nat) (z0 WR : List Bool) : Nat := (enc z0 (revApp WR [])).length + uBd k z0 (revApp WR [])

def itB (k : Nat) (z0 : List Bool) (B : Nat) (WR : List Bool) : Nat :=
  popA k z0 B WR + (80 * (mbB k z0 WR + 1) + (6 * WR.length + 6) + 1)

set_option maxRecDepth 20000 in
theorem it_run (k : Nat) (z0 : List Bool) (B : Nat) (WR : List Bool) (N : Nat) (x0 y : Nat -> List Bool)
    (h : Runs (scP k) N 0 x0 125 y) (hI : Inv z0 B WR y) :
    (Nat.ble WR.length B = false -> Exists fun M => Exists fun q => M <= N + ltB B WR.length /\
      Runs (scP k) M 0 x0 295 q /\ Fr y q) /\
    (Nat.ble WR.length B = true -> (uR k z0 (revApp WR []) = true -> Exists fun M => Exists fun q =>
      M <= N + popA k z0 B WR /\ Runs (scP k) M 0 x0 293 q /\ Fr y q) /\
      (uR k z0 (revApp WR []) = false -> Exists fun M => Exists fun q => M <= N + itB k z0 B WR /\
        Runs (scP k) M 0 x0 125 q /\ Inv z0 B (incR WR) q /\ Fr y q)) := by
  obtain ⟨y90, y91, y92, y62, y93, y94, y95, y96, yhi⟩ := hI
  have hA : Frag (scP k) 0 (scA k) := frag_pre (scP k) 0 (scA k) _ (Found.Pnp59.frag_self (scP k))
  have f125 : Frag (scP k) 125 (dupP 92 62 94 95) := frag_mid (scP k) 0 (scHead 251 ++ ([Ins.jmp 299] ++ ((mvallP 62 92).map (shift 120)))) (dupP 92 62 94 95) _ hA
  have f142 : Frag (scP k) 142 (dupP 90 96 94 95) := frag_mid (scP k) 0 (scHead 251 ++ ([Ins.jmp 299] ++ ((mvallP 62 92).map (shift 120) ++ ((dupP 92 62 94 95).map (shift 125))))) (dupP 90 96 94 95) _ hA
  have f159 : Frag (scP k) 159 (ltP 136) := frag_mid (scP k) 0 (scHead 251 ++ ([Ins.jmp 299] ++ ((mvallP 62 92).map (shift 120) ++ ((dupP 92 62 94 95).map (shift 125) ++ ((dupP 90 96 94 95).map (shift 142)))))) (ltP 136) _ hA
  have f162 : Frag (scP k) 162 (dupP 90 96 94 95) := frag_mid (scP k) 0 (scHead 251 ++ ([Ins.jmp 299] ++ ((mvallP 62 92).map (shift 120) ++ ((dupP 92 62 94 95).map (shift 125) ++ ((dupP 90 96 94 95).map (shift 142) ++ ((ltP 136).map (shift 159))))))) (dupP 90 96 94 95) _ hA
  have f179 : Frag (scP k) 179 (mvallP 96 113) := frag_mid (scP k) 0 (scHead 251 ++ ([Ins.jmp 299] ++ ((mvallP 62 92).map (shift 120) ++ ((dupP 92 62 94 95).map (shift 125) ++ ((dupP 90 96 94 95).map (shift 142) ++ ((ltP 136).map (shift 159) ++ ((dupP 90 96 94 95).map (shift 162)))))))) (mvallP 96 113) _ hA
  have f184 : Frag (scP k) 184 (dupP 91 113 94 95) := frag_mid (scP k) 0 (scHead 251 ++ ([Ins.jmp 299] ++ ((mvallP 62 92).map (shift 120) ++ ((dupP 92 62 94 95).map (shift 125) ++ ((dupP 90 96 94 95).map (shift 142) ++ ((ltP 136).map (shift 159) ++ ((dupP 90 96 94 95).map (shift 162) ++ ((mvallP 96 113).map (shift 179))))))))) (dupP 91 113 94 95) _ hA
  obtain ⟨y1, r1, a92, a62, a94, a95, g1⟩ := dup_run (scP k) 125 92 62 94 95 f125 rfl rfl rfl rfl rfl rfl y y94 y95
  have R1 := runs_seq _ _ _ _ _ _ _ _ _ h r1
  have b1 : N + (10 * (y 92).length + 3) <= N + (0 + (10 * B + 3)) := by
    rw [y92, tr_len]
    exact ch N N 0 _ (Nat.le_add_right N 0)
  have v90 : y1 90 = WR := by rw [g1 90 rfl, y90]
  obtain ⟨y2, r2, c90, c96, c94, c95, g2⟩ := dup_run (scP k) 142 90 96 94 95 f142 rfl rfl rfl rfl rfl rfl y1 a94 a95
  have R2 := runs_seq _ _ _ _ _ _ _ _ _ R1 r2
  have b2 : N + (10 * (y 92).length + 3) + (10 * (y1 90).length + 3) <=
      N + (0 + (10 * B + 3) + (10 * WR.length + 3)) := by
    rw [v90]
    exact ch _ N _ _ b1
  have w96 : y2 96 = WR := by rw [c96, v90, g1 96 rfl, y96, app_nil2]
  have w62 : y2 62 = tr B := by rw [g2 62 rfl, a62, y92, y62, app_nil2]
  have frA : forall j, j < 90 -> Nat.beq j 62 = false -> y2 j = y j := by
    intro j hj h62
    rw [g2 j (memN_lo j hj h62 _ rfl), g1 j (memN_lo j hj h62 _ rfl)]
  have lt := lt_runF (scP k) 159 136 f159 0 x0 WR B _ y2 R2 w96 w62
  refine And.intro (fun hb => ?_) (fun hb => ?_)
  · rw [hb] at lt
    obtain ⟨M3, z, b3, r3, gz⟩ := lt
    refine Exists.intro M3 (Exists.intro z (And.intro (ch2 _ _ N _ _ b2 b3) (And.intro r3 ?_)))
    intro j hj h62
    rw [gz j (beq_lt' j 96 (Nat.lt_trans hj (Found.Pnp2367.ble_le 91 96 rfl))) h62]
    exact frA j hj h62
  · rw [hb] at lt
    obtain ⟨M3, z, b3, r3, z96, z62, gz⟩ := lt
    have b3' := ch2 _ _ N _ _ b2 b3
    have hz : forall j, j < 90 -> Nat.beq j 62 = false -> z j = y j := by
      intro j hj h62
      rw [gz j (beq_lt' j 96 (Nat.lt_trans hj (Found.Pnp2367.ble_le 91 96 rfl))) h62]
      exact frA j hj h62
    have z90 : z 90 = WR := by rw [gz 90 rfl rfl, c90, v90]
    have z94 : z 94 = [] := by rw [gz 94 rfl rfl, c94]
    have z95 : z 95 = [] := by rw [gz 95 rfl rfl, c95]
    obtain ⟨y4, r4, d90, d96, d94, d95, g4⟩ := dup_run (scP k) 162 90 96 94 95 f162 rfl rfl rfl rfl rfl rfl z z94 z95
    have R4 := runs_seq _ _ _ _ _ _ _ _ _ r3 r4
    have b4 : M3 + (10 * (z 90).length + 3) <= N + (0 + (10 * B + 3) + (10 * WR.length + 3) +
        (2 * WR.length + B + 2) + (10 * WR.length + 3)) := by
      rw [z90]
      exact ch _ N _ _ b3'
    obtain ⟨y5, R5, m96, m113, g5⟩ := mv_step (scP k) _ 0 x0 179 y4 R4 96 113 f179 rfl
    have e96 : y4 96 = WR := by rw [d96, z90, z96, app_nil2]
    have b5 : M3 + (10 * (z 90).length + 3) + (3 * (y4 96).length + 1) <= N + (0 + (10 * B + 3) +
        (10 * WR.length + 3) + (2 * WR.length + B + 2) + (10 * WR.length + 3) + (3 * WR.length + 1)) := by
      rw [e96]
      exact ch _ N _ _ b4
    have e113 : y4 113 = [] := by
      rw [g4 113 rfl, gz 113 rfl rfl, g2 113 rfl, g1 113 rfl]
      exact yhi 113 (Found.Pnp2367.ble_le 100 113 rfl)
    have p94 : y5 94 = [] := by rw [g5 94 rfl rfl, d94]
    have p95 : y5 95 = [] := by rw [g5 95 rfl rfl, d95]
    obtain ⟨y6, r6, h91, h113, h94, h95, g6⟩ := dup_run (scP k) 184 91 113 94 95 f184 rfl rfl rfl rfl rfl rfl y5 p94 p95
    have R6 := runs_seq _ _ _ _ _ _ _ _ _ R5 r6
    have e91 : y5 91 = dbl z0 ++ tr 2 := by
      rw [g5 91 rfl rfl, g4 91 rfl, gz 91 rfl rfl, g2 91 rfl, g1 91 rfl, y91]
    have b6 : M3 + (10 * (z 90).length + 3) + (3 * (y4 96).length + 1) + (10 * (y5 91).length + 3) <=
        N + (0 + (10 * B + 3) + (10 * WR.length + 3) + (2 * WR.length + B + 2) + (10 * WR.length + 3) +
        (3 * WR.length + 1) + (10 * (dbl z0 ++ tr 2).length + 3)) := by
      rw [e91]
      exact ch _ N _ _ b5
    have R7 := Found.Pnp2345.jmp_after (scP k) _ 0 x0 201 y6 R6 (P2 k) (at201 k)
    have b7 := ch _ N _ 1 b6
    have s113 : y6 113 = enc z0 (revApp WR []) := by
      rw [h113, m113, e96, e113, e91]
      exact Found.Owf140.app_assoc' _ _ _
    have s_hi : forall i, 100 <= i -> Nat.beq i 113 = false -> y6 i = [] := by
      intro i hi h113'
      have m1 : memN i [91, 113, 94, 95] = false := by
        show (Nat.beq i 91 || (Nat.beq i 113 || (Nat.beq i 94 || (Nat.beq i 95 || false)))) = false
        rw [bg i 91 (Found.Pnp2367.ble_le 92 100 rfl) hi, h113', bg i 94 (Found.Pnp2367.ble_le 95 100 rfl) hi,
          bg i 95 (Found.Pnp2367.ble_le 96 100 rfl) hi]
        rfl
      rw [g6 i m1, g5 i (bg i 96 (Found.Pnp2367.ble_le 97 100 rfl) hi) h113', g4 i (memN_hi i hi _ rfl),
        gz i (bg i 96 (Found.Pnp2367.ble_le 97 100 rfl) hi) (bg i 62 (Found.Pnp2367.ble_le 63 100 rfl) hi),
        g2 i (memN_hi i hi _ rfl), g1 i (memN_hi i hi _ rfl)]
      exact yhi i hi
    obtain ⟨M8, q8, b8, R8, o8, q8lo, q8hi, q8len⟩ :=
      cu_run (scP k) (P2 k) k (f_call k) z0 (revApp WR []) _ 0 x0 y6 R7 s113 s_hi
    have b8' := ch2 _ _ N _ _ b7 b8
    have R9 := Found.Pnp2345.jmp_after (scP k) M8 0 x0 _ q8 R8 202 (at_ret2 k)
    have b9 := ch _ N _ 1 b8'
    have l100 : forall r, r + 1 <= 100 -> q8 r = y6 r := fun r hr => q8lo r hr
    have f90 : q8 90 = WR := by
      rw [l100 90 (Found.Pnp2367.ble_le 91 100 rfl), g6 90 rfl, g5 90 rfl rfl, d90, z90]
    have f91 : q8 91 = dbl z0 ++ tr 2 := by rw [l100 91 (Found.Pnp2367.ble_le 92 100 rfl), h91, e91]
    have f92 : q8 92 = tr B := by
      rw [l100 92 (Found.Pnp2367.ble_le 93 100 rfl), g6 92 rfl, g5 92 rfl rfl, g4 92 rfl, gz 92 rfl rfl,
        g2 92 rfl, a92, y92]
    have f62 : q8 62 = [] := by
      rw [l100 62 (Found.Pnp2367.ble_le 63 100 rfl), g6 62 rfl, g5 62 rfl rfl, g4 62 rfl, z62]
    have f93 : q8 93 = [] := by
      rw [l100 93 (Found.Pnp2367.ble_le 94 100 rfl), g6 93 rfl, g5 93 rfl rfl, g4 93 rfl, gz 93 rfl rfl,
        g2 93 rfl, g1 93 rfl, y93]
    have f94 : q8 94 = [] := by rw [l100 94 (Found.Pnp2367.ble_le 95 100 rfl), h94]
    have f95 : q8 95 = [] := by rw [l100 95 (Found.Pnp2367.ble_le 96 100 rfl), h95]
    have f96 : q8 96 = [] := by rw [l100 96 (Found.Pnp2367.ble_le 97 100 rfl), g6 96 rfl, m96]
    have fr8 : forall j, j < 90 -> Nat.beq j 62 = false -> q8 j = y j := by
      intro j hj h62
      have hj100 : j + 1 <= 100 := Nat.le_trans hj (Found.Pnp2367.ble_le 90 100 rfl)
      rw [l100 j hj100, g6 j (memN_lo j hj h62 _ rfl),
        g5 j (beq_lt' j 96 (Nat.lt_trans hj (Found.Pnp2367.ble_le 91 96 rfl)))
          (beq_lt' j 113 (Nat.lt_trans hj (Found.Pnp2367.ble_le 91 113 rfl))),
        g4 j (memN_lo j hj h62 _ rfl)]
      exact hz j hj h62
    have j116 : forall j, j < 90 -> Nat.beq j 116 = false := fun j hj =>
      beq_lt' j 116 (Nat.lt_trans hj (Found.Pnp2367.ble_le 91 116 rfl))
    have cont : forall (q : Nat -> List Bool) (M : Nat), Runs (scP k) M 0 x0 203 q -> M <= N + popA k z0 B WR ->
        (forall r, Nat.beq r 116 = false -> q r = q8 r) -> (q 116).length <= mbB k z0 WR ->
        Exists fun M => Exists fun q' => M <= N + itB k z0 B WR /\ Runs (scP k) M 0 x0 125 q' /\
          Inv z0 B (incR WR) q' /\ Fr y q' := by
      intro q M hq bq gq l116
      have hlen : forall j, j < 80 -> (q (100 + j)).length <= mbB k z0 WR := by
        intro j _
        cases e : Nat.beq (100 + j) 116 with
        | true =>
          rw [Found.Pnp2406.beq_true _ _ e]
          exact l116
        | false =>
          rw [gq _ e, Nat.add_comm 100 j]
          exact q8len j
      have hhi : forall j, 80 <= j -> q (j + 100) = [] := by
        intro j hj
        have hb : Nat.beq (j + 100) 116 = false := Found.Pnp2406.beq_gt (j + 100) 116 (Nat.lt_of_lt_of_le
          (Found.Pnp2367.ble_le 117 180 rfl) (Nat.add_le_add_right hj 100))
        cases e : Nat.beq (j + 100) 116 with
        | true => rw [Found.Pnp2406.beq_true _ _ e] at hb; cases hb
        | false => rw [gq _ e]; exact q8hi j hj
      obtain ⟨M', r, br, rr, ir, gr⟩ := cont_run k z0 B WR (mbB k z0 WR) M x0 q hq
        ((gq 90 rfl).trans f90) ((gq 91 rfl).trans f91) ((gq 92 rfl).trans f92) ((gq 62 rfl).trans f62)
        ((gq 93 rfl).trans f93) ((gq 94 rfl).trans f94) ((gq 95 rfl).trans f95) ((gq 96 rfl).trans f96) hlen hhi
      refine Exists.intro M' (Exists.intro r (And.intro (ch2 _ _ N _ _ bq br) (And.intro rr (And.intro ir ?_))))
      intro j hj h62
      have hj100 : j < 100 := Nat.lt_trans hj (Found.Pnp2367.ble_le 91 100 rfl)
      rw [gr j hj100 (beq_lt' j 90 hj) (beq_lt' j 93 (Nat.lt_trans hj (Found.Pnp2367.ble_le 91 93 rfl))),
        gq j (beq_lt' j 116 (Nat.lt_trans hj (Found.Pnp2367.ble_le 91 116 rfl)))]
      exact fr8 j hj h62
    have lq8 : (q8 116).length <= mbB k z0 WR := by
      have a := q8len 16
      exact a
    refine And.intro (fun hu => ?_) (fun hu => ?_)
    · cases hq : q8 116 with
      | nil =>
        rw [hq] at o8
        rw [hu] at o8
        cases o8
      | cons b t =>
        cases b with
        | false =>
          rw [hq] at o8
          rw [hu] at o8
          cases o8
        | true =>
          have R10 := Found.Pnp2345.pop_after (scP k) _ 0 x0 202 q8 R9 116 203 203 293 (at202 k) true t hq
          refine Exists.intro _ (Exists.intro _ (And.intro (ch _ N _ 1 b9) (And.intro R10 ?_)))
          intro j hj h62
          rw [upd_other _ 116 j _ (j116 j hj)]
          exact fr8 j hj h62
    · cases hq : q8 116 with
      | nil =>
        have R10 := runs_seq _ _ _ _ _ _ _ _ _ R9 (Found.Pnp70.run1_pop_nil (scP k) 202 116 203 203 293 (at202 k) q8 hq)
        exact cont q8 _ R10 (ch _ N _ 1 b9) (fun _ _ => rfl) lq8
      | cons b t =>
        cases b with
        | true =>
          rw [hq] at o8
          rw [hu] at o8
          cases o8
        | false =>
          have R10 := Found.Pnp2345.pop_after (scP k) _ 0 x0 202 q8 R9 116 203 203 293 (at202 k) false t hq
          refine cont _ _ R10 (ch _ N _ 1 b9) (fun r hr => upd_other _ 116 r _ hr) ?_
          · rw [upd_same]
            rw [hq] at lq8
            exact Nat.le_trans (Nat.le_succ t.length) lq8

end Found.Pnp2415

#print axioms Found.Pnp2415.beq_lt'
#print axioms Found.Pnp2415.memN_lo
#print axioms Found.Pnp2415.bg
#print axioms Found.Pnp2415.ch
#print axioms Found.Pnp2415.ch2
#print axioms Found.Pnp2415.lt_runF
#print axioms Found.Pnp2415.at201
#print axioms Found.Pnp2415.at202
#print axioms Found.Pnp2415.at292
#print axioms Found.Pnp2415.cont_run
#print axioms Found.Pnp2415.it_run
