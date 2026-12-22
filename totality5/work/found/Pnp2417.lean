/-
  T330 piece 2417. found/Pnp2417 -- the whole end-case scan (cell 3, step (S0')).

  Ef B + 1 = 2^(B+1) (Ef_pow). F is the round bound itB written with its lengths as parameters (itB_F) and is
  monotone (F_mono); uBd_le bounds the cost of the call of U by time_true. Kb k z0 is a bound for every round of
  the scan of z0 (kb_it, kb_lt). sc_run: on the input register file of enc z w' with takeR z = some c, scP k runs
  to its end ENDs k = |scP k| within scB k z w' c steps and leaves in register 16 the one bit
  scanB k (Z0 c) 0 (Ef B), where B = 1 * |Z0 c|^(k+1); by Pnp2416.scan_iff this bit is true exactly when U accepts
  enc (Z0 c) W for some W of length at most B.
    * Ef, Ef_pow, F, itB_F, F_mono, Tt, uBd_le, len_W, len_enc, len_Z0, Bv, Kb, kb_it, kb_lt, at119, at293, at294,
      at295, at296, scB, sc_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2416
import lib.Semi

namespace Found.Pnp2417

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len revApp_tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp59 (inpR inpR_13 inpR_other)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2377 (mv_step push_step)
open Found.Pnp2391 (powP powB pow_run)
open Found.Pnp2400 (uR)
open Found.Pnp2401 (bB)
open Found.Pnp2402 (fB)
open Found.Pnp2411 (itr)
open Found.Pnp2412 (Z0 scHead shB sh_run memN_hi len_dbl)
open Found.Pnp2413 (uBd)
open Found.Pnp2414 (scA scP ENDs f_pow at_ret1)
open Found.Pnp2415 (Inv Fr ltB itB ch ch2 bg)
open Found.Pnp2416 (scanB loop_run)

def Ef : Nat -> Nat
  | 0 => 1
  | B + 1 => 2 * Ef B + 1

theorem Ef_pow : forall B : Nat, Ef B + 1 = 2 ^ (B + 1)
  | 0 => rfl
  | B + 1 => by
    show 2 * Ef B + 1 + 1 = 2 ^ (B + 1) * 2
    have e : 2 * Ef B + 1 + 1 = 2 * (Ef B + 1) := by lib_nat
    rw [e, Ef_pow B]
    exact Nat.mul_comm 2 _

def F (B P Q L U : Nat) : Nat :=
  0 + (10 * B + 3) + (10 * L + 3) + (2 * L + B + 2) + (10 * L + 3) + (3 * L + 1) + (10 * P + 3) + 1 + U + 1 + 1 +
    (80 * (Q + U + 1) + (6 * L + 6) + 1)

theorem itB_F (k : Nat) (z0 : List Bool) (B : Nat) (WR : List Bool) :
    itB k z0 B WR = F B (dbl z0 ++ tr 2).length (enc z0 (revApp WR [])).length WR.length (uBd k z0 (revApp WR [])) :=
  rfl

theorem F_mono (B P Q L U Q' L' U' : Nat) (hQ : Q <= Q') (hL : L <= L') (hU : U <= U') :
    F B P Q L U <= F B P Q' L' U' := by
  have m10 : 10 * L + 3 <= 10 * L' + 3 := Nat.add_le_add_right (Nat.mul_le_mul_left 10 hL) 3
  have m2 : 2 * L + B + 2 <= 2 * L' + B + 2 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hL) B) 2
  have m3 : 3 * L + 1 <= 3 * L' + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hL) 1
  have m6 : 6 * L + 6 <= 6 * L' + 6 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hL) 6
  have m80 : 80 * (Q + U + 1) <= 80 * (Q' + U' + 1) :=
    Nat.mul_le_mul_left 80 (Nat.add_le_add_right (Nat.add_le_add hQ hU) 1)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left m10 _) m2) m10) m3) _) _)
    hU) _) _) (Nat.add_le_add_right (Nat.add_le_add m80 m6) 1)

def Tt (k n : Nat) : Nat := (16 * k + 3790) * (n + 1) ^ (k + 3)

theorem uBd_le (k : Nat) (z0 W : List Bool) (hb : Nat.ble W.length (1 * z0.length ^ (k + 1)) = true) :
    uBd k z0 W <= Tt k z0.length := by
  show fB k z0.length + (match Nat.ble W.length (1 * z0.length ^ (k + 1)) with
    | true => bB z0 W
    | false => 0) <= _
  rw [hb]
  exact Found.Pnp2403.time_true k z0 W hb

theorem len_W (WR : List Bool) : (revApp WR []).length = WR.length := by
  rw [Found.Pnp2389.len_rev]
  rfl

theorem len_enc (z0 W : List Bool) : (enc z0 W).length = 2 * z0.length + (W.length + 1 + 1) := by
  show (dbl z0 ++ (true :: true :: W)).length = _
  rw [Found.Pnp2398.len_appG, len_dbl]
  rfl

theorem len_Z0 (c : List Bool) : (Z0 c).length = 2 * c.length + 1 := by
  show (tr c.length ++ (false :: c)).length = _
  rw [Found.Pnp2398.len_appG, tr_len]
  show c.length + (c.length + 1) = 2 * c.length + 1
  lib_nat

def Bv (k : Nat) (z0 : List Bool) : Nat := 1 * z0.length ^ (k + 1)

def Kb (k : Nat) (z0 : List Bool) : Nat :=
  F (Bv k z0) (dbl z0 ++ tr 2).length (2 * z0.length + (Bv k z0 + 1 + 1)) (Bv k z0) (Tt k z0.length) +
    ltB (Bv k z0) (Bv k z0 + 1)

theorem kb_it (k : Nat) (z0 : List Bool) : forall WR : List Bool, Nat.ble WR.length (Bv k z0) = true ->
    itB k z0 (Bv k z0) WR <= Kb k z0 := by
  intro WR hb
  have hbW : Nat.ble (revApp WR []).length (1 * z0.length ^ (k + 1)) = true := by
    rw [len_W]
    exact hb
  have hL : WR.length <= Bv k z0 := Found.Pnp2367.ble_le _ _ hb
  have hU := uBd_le k z0 _ hbW
  have hQ : (enc z0 (revApp WR [])).length <= 2 * z0.length + (Bv k z0 + 1 + 1) := by
    rw [len_enc, len_W]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hL 1) 1) _
  rw [itB_F]
  exact Nat.le_trans (F_mono _ _ _ _ _ _ _ _ hQ hL hU) (Nat.le_add_right _ _)

theorem kb_lt (k : Nat) (z0 : List Bool) : ltB (Bv k z0) (Bv k z0 + 1) <= Kb k z0 := Nat.le_add_left _ _

set_option maxRecDepth 20000 in
theorem at119 (k : Nat) : nthI (scP k) 119 = some (Ins.jmp 299) := rfl

set_option maxRecDepth 20000 in
theorem at293 (k : Nat) : nthI (scP k) 293 = some (Ins.push 16 true) := rfl

set_option maxRecDepth 20000 in
theorem at294 (k : Nat) : nthI (scP k) 294 = some (Ins.jmp (ENDs k)) := rfl

set_option maxRecDepth 20000 in
theorem at295 (k : Nat) : nthI (scP k) 295 = some (Ins.push 16 false) := rfl

set_option maxRecDepth 20000 in
theorem at296 (k : Nat) : nthI (scP k) 296 = some (Ins.jmp (ENDs k)) := rfl

def scB (k : Nat) (z w' c : List Bool) : Nat :=
  shB z w' c + 1 + powB (k + 1) 1 (2 * c.length + 1) + 1 + (3 * Bv k (Z0 c) + 1) +
    (Ef (Bv k (Z0 c)) + 1) * Kb k (Z0 c) + 1 + 1

set_option maxRecDepth 20000 in
theorem sc_run (k : Nat) (z w' c : List Bool) (hc : Found.Pnp2394.takeR z = some c) :
    Exists fun N => Exists fun y => N <= scB k z w' c /\ Runs (scP k) N 0 (inpR (enc z w')) (ENDs k) y /\
      y 16 = [scanB k (Z0 c) 0 (Ef (Bv k (Z0 c)))] := by
  have hA : Frag (scP k) 0 (scA k) := frag_pre (scP k) 0 (scA k) _ (Found.Pnp59.frag_self (scP k))
  have fH : Frag (scP k) 0 (scHead 251) := frag_pre (scP k) 0 (scHead 251) _ hA
  have f120 : Frag (scP k) 120 (mvallP 62 92) := frag_mid (scP k) 0 (scHead 251 ++ [Ins.jmp 299]) (mvallP 62 92) _ hA
  have x0 : forall i, Nat.beq i 13 = false -> inpR (enc z w') i = [] := fun i h => inpR_other _ i h
  obtain ⟨M1, q1, b1, R1, p91, p61, p62, p94, p95, g1⟩ := sh_run (scP k) 0 251 fH z w' c hc 0 0 (inpR (enc z w'))
    (inpR (enc z w')) (Found.Pnp2402.runs0 (scP k) 0 _) (inpR_13 _) x0
  rw [Nat.zero_add] at b1
  have R1' := Found.Pnp2345.jmp_after (scP k) M1 0 _ 119 q1 R1 299 (at119 k)
  have b1' := ch M1 0 _ 1 (by rw [Nat.zero_add]; exact b1)
  have q60 : q1 60 = [] := by rw [g1 60 rfl]; exact x0 60 rfl
  have q63 : q1 63 = [] := by rw [g1 63 rfl]; exact x0 63 rfl
  have q64 : q1 64 = [] := by rw [g1 64 rfl]; exact x0 64 rfl
  obtain ⟨M2, z2, b2, R2, _, _, s62, _, _, g2⟩ := pow_run (2 * c.length + 1) 0 _ (scP k) (k + 1) 299 (f_pow k) 1
    (M1 + 1) q1 R1' q60 p61 p62 q63 q64
  have b2' := ch2 _ _ 0 _ _ b1' b2
  rw [← len_Z0 c] at s62
  have R2' := Found.Pnp2345.jmp_after (scP k) M2 0 _ _ z2 R2 120 (at_ret1 k)
  have b2'' := ch M2 0 _ 1 b2'
  obtain ⟨y3, R3, m62, m92, g3⟩ := mv_step (scP k) _ 0 _ 120 z2 R2' 62 92 f120 rfl
  have b3 : M2 + 1 + (3 * (z2 62).length + 1) <= 0 + (shB z w' c + 1 + powB (k + 1) 1 (2 * c.length + 1) + 1 +
      (3 * Bv k (Z0 c) + 1)) := by
    rw [s62, tr_len]
    exact ch _ 0 _ _ b2''
  have r92 : z2 92 = [] := by rw [g2 92 rfl, g1 92 rfl]; exact x0 92 rfl
  have hI : Inv (Z0 c) (Bv k (Z0 c)) (itr 0 []) y3 := by
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro m62 (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ ?_)))))))
    · rw [g3 90 rfl rfl, g2 90 rfl, g1 90 rfl]
      exact x0 90 rfl
    · rw [g3 91 rfl rfl, g2 91 rfl, p91]
    · rw [m92, s62, r92, revApp_tr, Found.Pnp2360.app_nil2]
      rfl
    · rw [g3 93 rfl rfl, g2 93 rfl, g1 93 rfl]
      exact x0 93 rfl
    · rw [g3 94 rfl rfl, g2 94 rfl, p94]
    · rw [g3 95 rfl rfl, g2 95 rfl, p95]
    · rw [g3 96 rfl rfl, g2 96 rfl, g1 96 rfl]
      exact x0 96 rfl
    · intro i hi
      rw [g3 i (bg i 62 (Found.Pnp2367.ble_le 63 100 rfl) hi) (bg i 92 (Found.Pnp2367.ble_le 93 100 rfl) hi),
        g2 i (memN_hi i hi _ rfl), g1 i (memN_hi i hi _ rfl)]
      exact x0 i (bg i 13 (Found.Pnp2367.ble_le 14 100 rfl) hi)
  obtain ⟨M4, q4, b4, R4, fr4⟩ := loop_run k (Z0 c) (Bv k (Z0 c)) (Ef (Bv k (Z0 c))) (Kb k (Z0 c))
    (Ef_pow _) _ (kb_it k (Z0 c)) (kb_lt k (Z0 c)) (Ef (Bv k (Z0 c))) 0 _ y3 (Nat.zero_add _) R3 hI
  have b4' := ch2 _ _ 0 _ _ b3 b4
  have v16 : q4 16 = [] := by
    rw [fr4 16 (Found.Pnp2367.ble_le 17 90 rfl) rfl, g3 16 rfl rfl, g2 16 rfl, g1 16 rfl]
    exact x0 16 rfl
  have fin : forall (b : Bool) (pc : Nat), Runs (scP k) M4 0 (inpR (enc z w')) pc q4 ->
      nthI (scP k) pc = some (Ins.push 16 b) -> nthI (scP k) (pc + 1) = some (Ins.jmp (ENDs k)) ->
      Exists fun N => Exists fun y => N <= scB k z w' c /\ Runs (scP k) N 0 (inpR (enc z w')) (ENDs k) y /\
        y 16 = [b] := by
    intro b pc hr h1 h2
    obtain ⟨y5, R5, e16, _⟩ := push_step (scP k) M4 0 _ pc q4 hr 16 b h1
    have R6 := Found.Pnp2345.jmp_after (scP k) _ 0 _ (pc + 1) y5 R5 (ENDs k) h2
    refine Exists.intro _ (Exists.intro y5 (And.intro ?_ (And.intro R6 ?_)))
    · have a := ch _ 0 _ 1 (ch _ 0 _ 1 b4')
      rw [Nat.zero_add] at a
      exact a
    · rw [e16, v16]
  cases hs : scanB k (Z0 c) 0 (Ef (Bv k (Z0 c))) with
  | true =>
    rw [hs] at R4
    exact fin true 293 R4 (at293 k) (at294 k)
  | false =>
    rw [hs] at R4
    exact fin false 295 R4 (at295 k) (at296 k)

end Found.Pnp2417

#print axioms Found.Pnp2417.Ef_pow
#print axioms Found.Pnp2417.itB_F
#print axioms Found.Pnp2417.F_mono
#print axioms Found.Pnp2417.uBd_le
#print axioms Found.Pnp2417.len_W
#print axioms Found.Pnp2417.len_enc
#print axioms Found.Pnp2417.len_Z0
#print axioms Found.Pnp2417.kb_it
#print axioms Found.Pnp2417.kb_lt
#print axioms Found.Pnp2417.at119
#print axioms Found.Pnp2417.at293
#print axioms Found.Pnp2417.at294
#print axioms Found.Pnp2417.at295
#print axioms Found.Pnp2417.at296
#print axioms Found.Pnp2417.sc_run
